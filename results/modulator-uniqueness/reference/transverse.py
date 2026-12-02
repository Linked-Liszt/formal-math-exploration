"""Arb interval proof of an open set of bad plates for each n=8,9,10,11.
Use a stored integer plate size from 6 through 11 and an integer precision.
"""
if __package__:
    from .scalars import integer
else:
    from scalars import integer
from flint import arb, acb, arb_mat, ctx

CENTERS = {
 6: "2.213605814267 .318757397212 1.367271333735 1.238132738205 -2.973282304326 -.342678997724 -.668",
 7: "-.045588444653 -.303569906590 .493401031611 .532310659941 .916730509999 -.430552954570 -.771531941337",
 8: ".053928505362 .350336172715 -.351400578757 -1.578685750253 .251154641441 -.867701433350 .688219862145 1.285698500858 -.2 .024 1.546",
 9: "-.736537026288 -2.061589507658 1.784793824427 -.647096483340 -1.281954654568 2.041772506239 -1.666059513897 -1.130657360980 -.248109402189 3.323 .226",
 10: "-.297982277843 1.012809386576 -1.258107278726 -.394830237744 .367204493474 -1.889805749100 -1.319095878395 .363326876542 -1.352499414528 1.951193229875 .226",
 11: "-.608441555738 -.324613279673 .762249745983 -1.288836871648 .104777981793 .244244810501 -.870338398814 1.331514573253 -.101998291190 -.692941211387 -.875981082504"
}

def check(n, digits=16):
    n = integer(n, "n")
    if n not in CENTERS:
        raise ValueError("n has no stored transverse centre")
    digits = integer(digits, "digits")
    ctx.prec=max(160,4*digits+64)
    word='10203333103'[:n]
    i=acb(0,1)
    w=acb(arb(2)/n).exp_pi_i()
    h=[sum(i**int(e)*w**((j*k)%n) for k,e in enumerate(word))/n for j in range(n)]
    s=3 if n<8 else 4
    def vectors(q):
        mid=2*(s-1)
        x=[acb(1)]+[acb(q[j],q[j+1]) for j in range(0,mid,2)]
        y=[acb(0),acb(q[mid])]+[acb(q[j],q[j+1]) for j in range(mid+1,len(q),2)]
        return x,y
    def evaluate(q):
        x,y=vectors(q)
        values=[]
        jac=[]
        for j in range(n):
            a=[h[(j-t)%n] for t in range(s)]
            f=sum(v*z for v,z in zip(a,x))
            g=sum(v*z for v,z in zip(a,y))
            values.append([(f*f.conjugate()-g*g.conjugate()).real])
            df=[f.conjugate()*a[t]*c for t in range(1,s) for c in (1,i)]
            dg=[-g.conjugate()*a[t]*c for t in range(1,s) for c in ((1,) if t==1 else (1,i))]
            jac.append([2*z.real for z in (df+dg)[:n]])
        return arb_mat(values),arb_mat(jac)
    center=[arb(v) for v in CENTERS[n].split()]
    r=arb('1e-8')
    box=[v+arb(0,r) if j<n else v for j,v in enumerate(center)]
    f,J=evaluate(center)
    B=J.inv().mid()
    _,Jbox=evaluate(box)
    I=arb_mat([[int(j==k) for k in range(n)] for j in range(n)])
    E=I-B*Jbox
    corr=B*f
    assert all(abs(corr[j,0])<r/2 and sum(abs(E[j,k]) for k in range(n))<arb('0.5') for j in range(n))
    # Refine a numerical center, then re-certify a smaller nested box.
    q=center[:]
    for _ in range(digits.bit_length()+2):
        val,jac=evaluate(q)
        step=jac.solve(val)
        q[:n]=[(q[j]-step[j,0]).mid() for j in range(n)]
    small=arb(10)**(-digits)
    tight=[v+arb(0,small) if j<n else v for j,v in enumerate(q)]
    assert all(abs(q[j]-center[j])+small<r for j in range(n))
    f,J=evaluate(q)
    B=J.inv().mid()
    _,Jbox=evaluate(tight)
    E=I-B*Jbox
    corr=B*f
    assert all(abs(corr[j,0])<small/2 and sum(abs(E[j,k]) for k in range(n))<arb('0.5') for j in range(n))
    return vectors(tight)

if __name__=='__main__':
    for n in CENTERS:
        print(n,check(n),'contractive')
