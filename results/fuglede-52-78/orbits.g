# Slopes are 1+field representative, with 14 for infinity.
p:=13;;
t:=PermList(Concatenation(List([0..12],x->1+(x+1) mod p),[14]));;
d:=PermList(Concatenation(List([0..12],x->1+(2*x) mod p),[14]));;
j:=PermList(Concatenation([14],List([1..12],x->1+PowerModInt(x,11,13)),[1]));;
A:=Group(t,d);; G:=Group(t,d,j);;
if Size(A)<>156 or Size(G)<>2184 then Error("wrong group"); fi;
for m in [4,6,9] do
  o:=OrbitsDomain(A,Combinations([1..13],m),OnSets);;
  if m=9 and (Length(o)<>7 or Sum(List(o,Size))<>715) then Error("nine-slopes");fi;
  if m=9 then
    expected:=[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,9],[0,1,2,3,4,5,6,7,10],
               [0,1,2,3,4,5,6,8,9],[0,1,2,3,4,5,6,8,10],[0,1,2,3,4,5,6,8,11],
               [0,1,2,3,4,5,7,9,10]];;
    if Set(List(o,orb->List(Minimum(orb),x->x-1)))<>Set(expected) then Error("nine-mask representatives");fi;
  fi;
  Print("AGL(1,13) sizes ",m,": ",List(o,Size),"\n");
od;
for reps in [[[10,11,12]],[[7,10,11,12],[8,10,11,12],[9,10,11,12]]] do
  seen:=[];;
  for s in reps do
    orbit:=Orbit(G,List(s,i->i+1),OnSets);;
    if not IsEmpty(Intersection(seen,orbit)) then Error("overlap");fi;
    Append(seen,orbit);
  od;
  if Length(seen)<>Binomial(14,Length(reps[1])) then Error("missing orbit");fi;
  Print("PGL covers ",Length(seen)," masks\n");
od;
# Exact 52 good-mask representatives (including infinity).
for batch in [[[0,1,2,3,4,5,7,13],[0,1,2,3,4,5,8,13],[0,1,2,3,4,5,6,13],[0,1,2,3,4,6,11,13],[0,1,2,3,5,6,9,13]],[[0,1,2,3,4,5,6,8,13],[0,1,2,3,4,5,6,7,13],[0,1,2,3,4,5,6,9,13]]] do
  cover:=[];;
  for s in batch do
    o:=Orbit(G,List(s,i->i+1),OnSets);;
    if not IsEmpty(Intersection(cover,o)) then Error("overlap");fi;
    Append(cover,o);
  od;
  if Length(cover)<>Binomial(14,Length(batch[1])) then Error("incomplete");fi;
od;
seen:=[];;
for s in [[0,1,2,3,7,13],[0,1,2,3,4,13],[0,1,2,3,5,13],[0,1,2,3,8,13],[0,1,2,6,9,13]] do
 o:=Orbit(G,List(s,i->i+1),OnSets);;
 if not IsEmpty(Intersection(seen,o)) then Error("overlap");fi;
 Append(seen,o);
od;
if Length(seen)<>Binomial(14,6) then Error("missing six-mask");fi;
Print("PGL covers ",Length(seen)," six-masks\n");
QUIT;
