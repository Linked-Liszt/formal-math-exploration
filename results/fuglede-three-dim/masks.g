# Independent GAP audit of all exact-mask orbits used by the projection tests.
# A finite slope s has label s+1; infinity has label 14.
p := 13;;
trans := PermList(Concatenation(List([0..12],x->1+(x+1) mod p),[14]));;
scale := PermList(Concatenation(List([0..12],x->1+(2*x) mod p),[14]));;
inv := PermList(Concatenation([14],List([1..12],x->1+PowerModInt(x,p-2,p)),[1]));;
group := Group(trans,scale,inv);;
if Size(group)<>2184 then Error("wrong projective group"); fi;
for masks in [[8255,8287,8303,8847,8495],[8383,8511,8319,10335,8815]] do
    covered := [];;
    for bits in masks do
        slopeSet := Filtered([1..14], i->QuoInt(bits,2^(i-1)) mod 2=1);;
        maskOrbit := Orbit(group,slopeSet,OnSets);;
        if not IsEmpty(Intersection(covered,maskOrbit)) then Error("overlap"); fi;
        covered := Union(covered,maskOrbit);;
    od;
    if Length(covered)<>Binomial(14,Length(slopeSet)) then Error("incomplete"); fi;
    Print("k=",Length(slopeSet)," literal masks=",Length(covered),"\n");
od;
QUIT;
