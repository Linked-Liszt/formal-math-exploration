from replay import row

published = [0,1,2,3,4,5,7,9,11,14,16,20,23,27,31,35,40,45,50]
opt = [0]
for n in range(2,21):
    for d in range(opt[-1]+1,64):
        found, nodes, r, room, *marks = row("ruler_search",(n,d,*opt))
        print(n,d,found,nodes,r,room,marks,flush=True)
        if found:
            assert len(marks) == n and marks == sorted(set(marks))
            assert marks[0] == 0 and marks[-1] == d
            assert max(sum(x+i in marks for x in marks) for i in range(1,d+1)) <= 5
            if n<=len(published):
                assert d==published[n-1]
            opt.append(d)
            break
    else:
        raise RuntimeError("no witness through 63")
