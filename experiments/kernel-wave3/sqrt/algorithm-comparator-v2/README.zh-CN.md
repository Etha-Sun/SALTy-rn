# comparator v2 proof strategy candidate

Ordinary C is identical to comparator-v1, whose comparator/body/links are recorded
there. This variant adds only a checked CASES cut on the actually returned C int
being zero, using its already checked 0-or-1 postcondition to identify the term.
Every generated branch must close; no new assumption, private precondition, public
domain restriction, or model law is added. Original full IEEE sqrt remains open.

`comparator-search-v2/raw.json` finally closes 16/16 (39.699 seconds). Both
square-bound preservation VCs have tactics=1/subgoals=2/proved=2; CVC5 leaf time
is about 0.036 seconds. Initial bounds, all private call preconditions and the
integer termination variant are included. This is only a machine-double bracket,
not real multiplication exactness or the complete IEEE sqrt postcondition.
