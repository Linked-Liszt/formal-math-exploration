E=ellinit([359/320,663/6400,663/6400,0,0]);
A=[-663/4900,33813/1372000]; T=[0,0];
print("on curve ",ellisoncurve(E,A),", torsion order ",ellorder(E,T),", order(A), 0 means infinite: ",ellorder(E,A));
forprime(p=11,97,if(denominator(E.disc)%p && numerator(E.disc)%p && denominator(A[2])%p,my(G=ellinit(E[1..5],p),P=ellmul(G,A,12));if(#P==2,print("p=",p,"; 12A mod p = ",lift(P));break)));
print("rank bounds ",ellrank(E)[1..2]);
print("torsion structure and PARI generators ",elltors(E));
print("canonical height of A (numerical diagnostic only) ",ellheight(E,A));
