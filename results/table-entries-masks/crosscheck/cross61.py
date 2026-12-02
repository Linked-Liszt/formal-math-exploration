"""Secondary check of the unexpected 61 control using the submission's
exact-cover engine and its published-word / hole-orbit preparation."""
import subprocess
import sys
from pathlib import Path
src=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(src))
from ooc import specifications

work=Path(sys.argv[1])
program=work/'paper-ooc'
subprocess.run(['g++','-O3','-march=native','-std=c++20',src/'ooc.cpp','-o',program],check=True)
total=perfect=0
for units,blocks,tasks in specifications(61):
    lines=[(len(blocks),len(tasks))]+[(m,k,c) for (m,k),c in blocks.items()]+tasks
    data=''.join(' '.join(map(str,row))+'\n' for row in lines)
    result=subprocess.check_output([program,'0'],input=data,text=True)
    records=[tuple(map(int,row.split())) for row in result.splitlines()]
    assert [(m,o) for m,o,c in records]==tasks
    total+=len(units)*sum(o*c for m,o,c in records)
    perfect+=len(units)*records[0][2]
print(divmod(total,60),divmod(perfect,60))
