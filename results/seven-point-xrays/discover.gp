\\ Search for a torsion orbit on the identity component and a second rational orbit to its left.
params(n,t) = {
  if(n==5,return([t,t]));
  if(n==7,return([t^3-t^2,t^2-t]));
  if(n==8,my(b=(2*t-1)*(t-1));return([b,b/t]));
  if(n==9,my(c=t^2*(t-1));return([c*(t*(t-1)+1),c]));
  if(n==10,my(d=t-(t-1)^2,c=(2*t^3-3*t^2+t)/d);return([c*t^2/d,c]));
  if(n==12,my(c=(3*t^2-3*t+1)*(t-2*t^2)/(t-1)^3);return([c*(-2*t^2+2*t-1)/(t-1),c]));
}
findcurve(n) = {
  for(l=1,20,for(k=-50,50,
    if(gcd(l,k)!=1 || k==l || k==0 || 2*k==l,next);
    my(t=k/l,bc=params(n,t),b=bc[1],c=bc[2],E=ellinit([1-c,-b,-b,0,0]));
    if(#E==0 || E.disc<=0,next);
    my(pts=ellratpoints(E,5000));
    for(j=1,#pts,
      my(P=pts[j]);
      if(ellorder(E,P)!=0,next);
      my(xs=vector(n,i,elladd(E,P,ellmul(E,[0,0],i))[1]));
      if(vecmax(xs)<vecmin(vector(n-1,i,ellmul(E,[0,0],i)[1])),return([n,t,P,E[1..5]]))
    )
  ));
}
for(i=1,6,print(findcurve([5,7,8,9,10,12][i])))
