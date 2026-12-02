"""Verify the indexed minors by Laurent coefficient convolution, without phase sampling."""
import json
from pathlib import Path
from random import Random
import numpy as np

P = 65537


def reduce_matrix(matrix, augmented=False):
    a = matrix.copy() % P
    det = 1
    for j in range(len(a)):
        choices = np.flatnonzero(a[j:,j])
        if not len(choices):
            return 0, None
        i = j+int(choices[0])
        if i!=j:
            a[[i,j]] = a[[j,i]]
            det = -det
        pivot = int(a[j,j])
        det = det*pivot%P
        a[j] = a[j]*pow(pivot,-1,P)%P
        targets = np.arange(len(a))!=j if augmented else np.arange(len(a))>j
        a[targets] = (a[targets]-a[targets,j,None]*a[j])%P
    return det, a[:,-1]


def quadrature(degree):
    # Select t directly wherever both square roots exist and fit weights
    # to integral(t^j) = 1/(j+1) on the whole monomial basis.
    roots = {x*x%P:x for x in range((P+1)//2)}
    nodes = [t for t in range(2,P) if t in roots and (1-t)%P in roots][:degree+1]
    system = np.array([[pow(t,j,P) for t in nodes]+[pow(j+1,-1,P)]
                       for j in range(degree+1)],dtype=np.int64)
    det, weights = reduce_matrix(system,True)
    assert det and np.all(system[:,:-1]@weights%P==system[:,-1])
    return [(roots[t],roots[(1-t)%P]) for t in nodes],weights


def rotation(l,c,s):
    # Dehomogenize at Y=1 and multiply the linear factors as polynomials.
    columns = []
    for a in range(2*l+1):
        v = np.array([1],dtype=np.int64)
        for _ in range(a):
            v = np.convolve(v,[s,c])%P
        for _ in range(2*l-a):
            v = np.convolve(v,[c,-s])%P
        columns.append(v)
    return np.stack(columns,axis=1)


def verify(F,record):
    nodes,w = quadrature(3*F)
    width=2*F+1
    D=F*(F+2)
    rng=Random(4711)
    x=np.array([[rng.randrange(P) for j in range(D)] for h in range(2)])
    deriv=np.zeros((width,len(nodes),D),dtype=np.int64)
    frequency=[]
    start=0
    for l in range(1,F+1):
        band=slice(F-l,F+l+1)
        block=slice(start,start+2*l+1)
        equator=rotation(l,1,1)[l]
        for j,(c,s) in enumerate(nodes):
            deriv[band,j,block]=equator[:,None]*rotation(l,c,s)%P
        frequency.extend(range(-l,l+1))
        start+=2*l+1
    freq=np.array(frequency)
    # Fourier coefficients in the remaining input azimuth; the outer azimuth
    # simply requires the output weights to add to zero.
    values=np.zeros((2,width,len(nodes),width),dtype=np.int64)
    for m in range(-F,F+1):
        for shell in (0,1):
            values[shell,:,:,F+m]=deriv[:,:,freq==m]@x[shell,freq==m]%P
    val=values.reshape(2*width,len(nodes),width)
    assert all(0<=j<2*D for j in record['columns'])
    jac=[]
    for row in record['rows']:
        assert len(row) in (2,3) and all(0<=i<2*width for i in row)
        assert sum(i%width-F for i in row)==0
        grad=np.zeros((2,D),dtype=np.int64)
        for j,i in enumerate(row):
            shell,k=divmod(i,width)
            others=row[:j]+row[j+1:]
            if len(others)==1:
                complement=val[others[0]][:,F-freq]
            else:
                v,u=val[others]
                conv=np.array([np.convolve(a,b)%P for a,b in zip(v,u)])
                complement=conv[:,2*F-freq]
            grad[shell]+=w @ (deriv[k]*complement%P)%P
        jac.append(grad.ravel()[record['columns']])
    assert len(set(record['columns']))==len(jac)==2*D-3
    assert len(set(map(tuple,record['rows'])))==len(jac)
    det,_=reduce_matrix(np.array(jac))
    assert det==record['det'] and det!=0
    print(F,len(jac),det,flush=True)


if __name__=='__main__':
    records=json.loads((Path(__file__).resolve().parents[1]/'minors.json').read_text())
    for key,record in records.items():
        verify(int(key),record)
