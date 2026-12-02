"""Shared paths/token helper for reusable annotation preparers; no C rewrite."""
import json,pathlib,re
PKG=pathlib.Path(__file__).resolve().parents[2]
_settings=json.loads((PKG/'environment.json').read_text())
ROOT=pathlib.Path(_settings['toolchain_root'])
LIB=PKG/'vendor/intrinsics-v1.6.6'
ENV=pathlib.Path(_settings['env_exec'])
def tokens(s):
    s=re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
    return re.findall(r'\w+|[^\s\w]',s)
