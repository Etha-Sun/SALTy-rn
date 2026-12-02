"""Query targets outside the source's local Import context.

This makes Coq print canonical names instead of names shortened by a local
Import Snaive_C_Rules64. The allowlist itself is unchanged.
"""
import pathlib,re
def write_probe(directory,namespace,source):
    source=pathlib.Path(source);module=source.stem
    targets=re.findall(r'^Print Assumptions (.+)\.$',source.read_text(),re.M)
    probe=pathlib.Path(directory)/(module+'_Assumptions.v')
    probe.write_text(f'From {namespace} Require Import {module}.\nSet Printing All.\n'+
        ''.join(f'Print Assumptions {module}.{target}.\n' for target in targets))
    return probe,len(targets)
