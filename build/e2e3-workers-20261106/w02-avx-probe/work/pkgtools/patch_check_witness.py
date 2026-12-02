p = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work/f32-vabs-avx-v2/proof/check.py'
s = open(p).read()
a = s.index("        variables, var_types, pure, spatial = witness_statement(goal_text)")
b = s.index("        (run / 'coq/Unit/Witness.v').write_text(text)")
new = """        variables, var_types, pure, spatial = witness_statement(goal_text)
        proof = (PKG / 'proof/witness/NonEmpty.v').read_text()
        text, statement = witness_text(variables, var_types, pure, spatial, proof)
"""
s = s[:a] + new + s[b:]
func = '''def witness_text(variables, var_types, pure, spatial, proof):
    binders = ' '.join('(%s : %s)' % (v, var_types[v]) for v in variables)
    header = ('Require Import Coq.ZArith.ZArith.\\nRequire Import Coq.Lists.List.\\nRequire Import Coq.micromega.Psatz.\\n'
              'Require Import SetsClass.SetsClass. Import SetsNotation.\\nFrom SimpleC.SL Require Import Mem SeparationLogic.\\n'
              'From AvxShim Require Import AvxModel.\\nLocal Open Scope Z_scope.\\nLocal Open Scope sets.\\nLocal Open Scope list.\\n'
              'Import Snaive_C_Rules64.\\nLocal Open Scope sac.\\n')
    statement = ('Definition equivalent_pre_satisfiable (g0 : Z) : Prop :=\\n  exists %s (s : model),\\n    %s /\\\\\\n    (%s) s.\\n'
                 % (binders, ' /\\\\ '.join(pure), spatial))
    text = (header + statement + '\\n' + proof +
            '\\nDefinition witness_check : forall g0, 16 <= g0 -> g0 <= 1000000 -> g0 mod 4 = 0 -> equivalent_pre_satisfiable g0 := equivalent_pre_nonempty.\\n'
            'Print Assumptions witness_check.\\n')
    return text, statement


'''
s = s.replace("def main():", func + "def main():", 1)
open(p, 'w').write(s)
