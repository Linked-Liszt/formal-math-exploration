"""Recompute and compare all census tables. Use a scratch directory as the argument."""
import csv
from pathlib import Path
import argparse
import filecmp
import cells,images,tomography,support,cone

def combine(work):
    def join(name,prefix,files):
        with (work/name).open('w') as output:
            writer=csv.writer(output)
            for i,(path,values) in enumerate(files):
                with path.open() as f:
                    reader=csv.reader(f)
                    title=next(reader)
                    if i==0: writer.writerow([*prefix,*title])
                    writer.writerows([*values,*row] for row in reader)
    join('cells.csv',['p'],[(work/f'cells-{p}.csv',[p]) for p in (2,3,4,5)])
    join('images.csv',['h','w','sampling'],
         [(work/f'image-{h}x{w}-{mode}.csv',[h,w,mode]) for h in range(2,5)
          for w in range(h,{2:11,3:8,4:6}[h]) for mode in ('padded','periodic')])

def run(work,conditioning):
    home=Path(__file__).resolve().parent
    work.mkdir(parents=True,exist_ok=True)
    if work.resolve()==home: raise ValueError('Use a separate output directory')
    cells.run(work)
    images.run(work)
    tomography.run(work,conditioning)
    support.run(work)
    cone.run(work)
    combine(work)
    for name in ('cells','images','support','cone'):
        assert filecmp.cmp(home/(name+'.csv'),work/(name+'.csv'),shallow=False),name
    with (home/'tomography.csv').open() as f,(work/'tomography.csv').open() as g:
        for row,other in zip(csv.DictReader(f),csv.DictReader(g),strict=True):
            a,b=row.pop('condition_2'),other.pop('condition_2')
            assert row==other
            if conditioning and a!='inf': assert abs(float(a)/float(b)-1)<1e-5
    print('All exact tables reproduced.')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--conditioning',action='store_true',help='also compute numerical condition numbers with numpy')
    args=p.parse_args()
    run(args.work,args.conditioning)
