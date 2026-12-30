"""Ensure malformed witnesses are rejected, using one example per rule."""
from csv import reader
from pathlib import Path
from verify import check_witness

examples = {}
with Path(__file__).with_name("Witnesses.csv").open(encoding="utf8") as stream:
    data = reader(stream)
    next(data)
    for k,a,b,stage,rule,*rest in data:
        examples.setdefault(rule, [int(k),int(a),int(b),stage,rule,*map(int,rest)])

rejected = 0
for rule,values in sorted(examples.items()):
    check_witness(*values)
    for pos in (1,2,5,6,7,8,9,10,11):
        changed = list(values)
        changed[pos] = 4 if pos == 5 else changed[pos]+1
        try:
            check_witness(*changed)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError((rule,pos,"altered witness accepted"))
print("Rejected",rejected,"modified witnesses across",len(examples),"rule fields.")
