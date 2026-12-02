# Run with ROOT of output supplied as GAP variable outdir.
# Elements and site labels use lexicographic order on cyclic coordinates.
RunGrid := function(ns, maxk)
  local E,n,zero,add,generators,images,perms,t,i,j,v,im,perm,A,k,orb,s,name;
  E:=Cartesian(List(ns,q->[0..q-1])); n:=Length(E);
  zero:=List(ns,q->0);
  add:=function(a,b) return List([1..Length(ns)],i->(a[i]+b[i]) mod ns[i]); end;
  generators:=IdentityMat(Length(ns));
  perms:=List(generators,g->PermList(List(E,a->PositionSorted(E,add(a,g)))));
  images:=List(ns,q->Filtered(E,a->ForAll([1..Length(ns)],j->q*a[j] mod ns[j]=0)));
  A:=Group(perms);
  for t in Cartesian(images) do
    im:=List(E,a->PositionSorted(E,List([1..Length(ns)],j->
      Sum([1..Length(ns)],i->a[i]*t[i][j]) mod ns[j])));
    if Size(Set(im))=n then
      perm:=PermList(im);
      if not perm in A then A:=ClosureGroup(A,perm); fi;
    fi;
  od;
  name:=Concatenation(outdir,"/",JoinStringsWithSeparator(List(ns,String),"x"),".txt");
  PrintTo(name,"# k orbit_size sites (zero based)\n");
  for k in [3..maxk] do
    for orb in OrbitsDomain(A,Combinations([1..n],k),OnSets) do
      s:=orb[1];
      AppendTo(name,k," ",Length(orb)," ",JoinStringsWithSeparator(List(s,i->String(i-1)),","),"\n");
    od;
  od;
end;
IndicatorForSmall:=function(n) if n<=12 then return 1; fi; return 0; end;
for n in [2..6] do
  for m in List([1..QuoInt(36,n*n)],i->i*n) do
    RunGrid([n,m],Minimum(n*m,4+IndicatorForSmall(n*m)*(QuoInt(n*m+Gcd(n,2)*Gcd(m,2),2)-5)));
  od;
od;
RunGrid([2,2,2],7);
RunGrid([2,2,4],5);
RunGrid([2,2,3],7);
RunGrid([3,3,3],4);
RunGrid([7,7],4);
QUIT;
