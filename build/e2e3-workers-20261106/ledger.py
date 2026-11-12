#!/usr/bin/env python3
"""Aggregate worker runs into LEDGER.json / LEDGER.md (time, tokens, cost, retries).

Reads <root>/w*/runs/run*/{meta.json,events.jsonl}. Missing data is reported as null ("unknown"),
never as zero. Supervisor-approval status comes from <worker>/APPROVAL.json if present.
"""
import json, sys
from pathlib import Path


def scope_live(run):
    """True if the systemd scope of this run is still active."""
    import subprocess
    unit = f'vekto-{run.parent.parent.name}-{run.name}.scope'
    return subprocess.run(['systemctl', '--user', 'is-active', unit], capture_output=True, text=True).stdout.strip() == 'active'

root = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parent)
workers = []
for w in sorted(root.glob('w*')):
    if not w.is_dir():
        continue
    runs = []
    for r in sorted((w / 'runs').glob('run*')):
        meta = json.loads((r / 'meta.json').read_text()) if (r / 'meta.json').exists() else {}
        # A run may contain several result events (the worker is re-woken by its own background
        # tasks). duration/usage are per segment -> sum; total_cost_usd is cumulative -> last.
        results, session, msgs = [], None, {}
        ev = r / 'events.jsonl'
        if ev.exists():
            for line in ev.read_text(errors='replace').splitlines():
                try:
                    e = json.loads(line)
                except ValueError:
                    continue
                session = e.get('session_id') or session
                if e.get('type') == 'result':
                    results.append(e)
                elif e.get('type') == 'assistant':
                    m = e.get('message') or {}
                    if m.get('id') and m.get('usage'):
                        msgs[m['id']] = m['usage']  # one API call may be split over several events
        # Tokens: `usage` in a result event covers only its last turn; `modelUsage` is cumulative for
        # the process -> take it from the last result. Runs without a result (still running, or stopped
        # by the supervisor) fall back to summing per-API-call usage of assistant messages (partial=True).
        tok, partial = None, False
        if results and results[-1].get('modelUsage'):
            mu = results[-1]['modelUsage'].values()
            tok = {'input_tokens': sum(x.get('inputTokens') or 0 for x in mu),
                   'output_tokens': sum(x.get('outputTokens') or 0 for x in mu),
                   'cache_read_tokens': sum(x.get('cacheReadInputTokens') or 0 for x in mu),
                   'cache_write_tokens': sum(x.get('cacheCreationInputTokens') or 0 for x in mu)}
        if msgs and (tok is None or 'exit_code' not in meta):
            partial = tok is None or 'exit_code' not in meta
            tok = {'input_tokens': sum(u.get('input_tokens') or 0 for u in msgs.values()),
                   'output_tokens': sum(u.get('output_tokens') or 0 for u in msgs.values()),
                   'cache_read_tokens': sum(u.get('cache_read_input_tokens') or 0 for u in msgs.values()),
                   'cache_write_tokens': sum(u.get('cache_creation_input_tokens') or 0 for u in msgs.values())}
        # Wall clock from meta (launch -> exit, or -> now while running).
        import time, calendar
        def ts(s):
            return calendar.timegm(time.strptime(s, '%Y-%m-%dT%H:%M:%SZ')) if s else None
        st, en = ts(meta.get('started_utc')), ts(meta.get('ended_utc'))
        live = scope_live(r) if 'exit_code' not in meta else False
        if en is None and not live and (r / 'events.jsonl').exists():
            en = (r / 'events.jsonl').stat().st_mtime  # process died without exit code -> end at last event
        wall = (en or time.time()) - st if st else None
        runs.append({
            'run': r.name, 'session_id': session, 'model': meta.get('model'), 'effort': meta.get('effort'),
            'started_utc': meta.get('started_utc'), 'ended_utc': meta.get('ended_utc'),
            'exit_code': meta.get('exit_code'), 'resume_of': meta.get('resume'),
            'running': live and not any(p.name > r.name for p in r.parent.glob('run*')),
            'wall_s': round(wall, 1) if wall is not None else None,
            'api_duration_s': round(sum(x.get('duration_api_ms') or 0 for x in results) / 1000, 1) if results else None,
            'turns': sum(x.get('num_turns') or 0 for x in results) if results else None,
            'is_error': any(x.get('is_error') for x in results) if results else None,
            'tokens_partial': partial,
            'input_tokens': (tok or {}).get('input_tokens'), 'output_tokens': (tok or {}).get('output_tokens'),
            'cache_read_tokens': (tok or {}).get('cache_read_tokens'),
            'cache_write_tokens': (tok or {}).get('cache_write_tokens'),
            'cost_usd': results[-1].get('total_cost_usd') if results else None,
        })
    approval = json.loads((w / 'APPROVAL.json').read_text()) if (w / 'APPROVAL.json').exists() else None

    def total(key):
        vals = [x[key] for x in runs if x[key] is not None]
        return round(sum(vals), 4) if vals else None
    workers.append({'worker': w.name, 'runs': runs, 'run_count': len(runs),
                    'failed_or_error_runs': sum(1 for x in runs if x['exit_code'] not in (0, None) or x['is_error']),
                    'total_wall_s': total('wall_s'), 'running': any(x['running'] for x in runs),
                    'tokens_partial': any(x['tokens_partial'] or x['output_tokens'] is None for x in runs),
                    'total_cache_write_tokens': total('cache_write_tokens'), 'total_output_tokens': total('output_tokens'),
                    'total_input_tokens': total('input_tokens'), 'total_cache_read_tokens': total('cache_read_tokens'),
                    'total_cost_usd': total('cost_usd'), 'approval': approval})
(root / 'LEDGER.json').write_text(json.dumps(workers, indent=2) + '\n')
lines = ['# E2/E3 worker ledger（自动生成，勿手改；null = 未知）', '',
         '墙钟 = 各 run 启动到结束之和（在跑的算到现在；进程已死但没记退出码的算到最后一个事件）；token 来自最后一个 result 的 modelUsage，没有 result 的 run（在跑，或被监督者停掉）用 assistant 消息逐次累加（标 *，只是下限：流式事件里的输出 token 只记首段，严重低估；cache 读写较可靠）；费用是 API 价格估算，不是实际扣费。', '',
         '| worker | runs | 在跑 | 失败/错误 | 墙钟 h | 输入 tok | 输出 tok | cache 读 tok | cache 写 tok | 估算 USD | 监督者审批 |',
         '|---|---|---|---|---|---|---|---|---|---|---|']
for w in workers:
    a = w['approval']['status'] if w['approval'] else '未审'
    star = '*' if w['tokens_partial'] else ''
    h = round(w['total_wall_s'] / 3600, 2) if w['total_wall_s'] is not None else None
    lines.append(f"| {w['worker']} | {w['run_count']} | {'是' if w['running'] else ''} | {w['failed_or_error_runs']} | {h} | "
                 f"{w['total_input_tokens']}{star} | {w['total_output_tokens']}{star} | {w['total_cache_read_tokens']}{star} | "
                 f"{w['total_cache_write_tokens']}{star} | {w['total_cost_usd']}{star} | {a[:60]} |")
(root / 'LEDGER.md').write_text('\n'.join(lines) + '\n')
print('\n'.join(lines))
