"""Print the independent Singular instance for the 16-bin binary Fresnel plate."""
from reference.certificates import field_matrix,factors,roots

if __name__=='__main__':
    ph=roots('0020222200202202')
    p,A,B=factors(16,5,ph,chirp=True)
    L=field_matrix([[a*b%p for a in u for b in v] for u,v in zip(A,B)],p)
    basis=L.nullspace().to_Matrix().tolist()
    variables=['x'+str(j) for j in range(len(basis))]
    print('ring r=%d,(%s),dp;'%(p,','.join(variables)))
    entries=['+'.join(str(int(v[k])%p)+'*'+x for x,v in zip(variables,basis)) for k in range(25)]
    print('matrix H[5][5]='+','.join(entries)+';')
    print('ideal I=minor(H,3); ideal G=std(I); dim(G); vdim(G);')
