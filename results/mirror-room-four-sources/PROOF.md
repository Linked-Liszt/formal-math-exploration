# Hole-free lattice rooms require twelve sides per source

**Claim (paper proof, awaiting independent review).** For each integer $M\ge1$, the minimum number of sides of a hole-free lattice room on the isosceles right-triangle tiling with exactly $M$ sources is $12M$. Sections 1–3 below give a finite, independently executable exclusion for $M=2,3,4$. Section 4 gives a proof for every $M$ without a search.

## 1. Tile and side counts

Use the checkerboard-diagonal tiling of Definition 2.1. A has two even coordinates, B two odd coordinates, and C exactly one odd coordinate. Each triangle has one vertex of each type. Its angle at C is a right angle. A source is an interior A. Every B and C in the room is a corner. The room is a closed union of triangles with connected interior and one simple polygon as boundary. Write $T,N,M,f$ for the numbers of tiles, maximal straight sides, sources and flat boundary lattice points.

The elementary boundary edges are primitive lattice segments. There are $b=N+f$ of them, and $M+b$ tile vertices. With $E$ tile edges, triangle-edge incidence gives $3T=2E-b$. Euler's formula for the disk gives $M+b-E+T=1$. Therefore
$$
 N=T-2M+2-f. \tag{1}
$$

At each occupied boundary vertex, the incident tiles form one consecutive fan. This follows by intersecting the room with a sufficiently small circle about the vertex. At C, two occupied sectors would be flat or pinched, and four would put C in the interior. Thus every occupied C has one or three tiles. A triple has one A–C spoke with tiles on both sides, called full. At the other A adjacent to C it has just one tile. A singleton has no full spoke. Write $U$ for the number of triples and $Q$ for the number of singletons. Since every tile has one C, $T=3U+Q$. Each source owns four full spokes. Every flat A owns at least one, since some axial ray lies strictly inside its half-plane of tiles. Distinct A's own different spokes. Set $K=U-4M$, the number owned by non-sources. Thus $0\le f\le K$ and
$$
 T=12M+3K+Q,\qquad N=10M+2+3K-f+Q\ge 10M+2+2K. \tag{2}
$$
In the paper's notation $K=f+\delta$. At four sources and $N\le47$, this gives $K\le2$, $f\le2$, and by (1) $T=N+6+f\le55$. The four twelve-tile modules are disjoint in tile interiors because their C-points are distinct: a shared source-adjacent C would have all four tiles. Thus at most seven further tiles are available.

## 2. A tree recording all full spokes

Make a vertex for each occupied A, representing its entire fan of tiles. For each triple at C draw an arrow from the owner of its full spoke to the other A of the triple. In units of two original grid spacings along each axis, this is an oriented subgraph of the ordinary unit square grid. Two adjacent A sites have a unique C midpoint. There are no parallel edges or pairs of opposing arrows.

**Tree lemma.** The underlying unoriented graph is a tree. To see this, first join triangles across shared edges. This dual graph is connected: join two triangle interiors by an interior polygonal path in general position. The number of its edges is $(3T-b)/2=T+M-1$. At an A with $t$ incident tiles, internal adjacencies of its fan number $t-1$ for a boundary A and $t$ for a source. If $V$ sites are occupied, the internal fan adjacencies therefore total $T-V+M$. Contract each connected fan and discard its internal adjacencies. The remaining adjacencies cross B–C edges. At a triple there is exactly one such shared B–C edge, and at a singleton there is none. These are precisely the arrows just defined. The quotient stays connected and has $V-1$ edges.

A source sends all four arrows, and receives none. In particular two sources cannot be adjacent. A non-source has a consecutive block of one to seven of the eight 45-degree sectors at its site. At each axial spoke there are three cases. Two sectors incident to the spoke force an outgoing arrow. One sector gives an incoming arrow or no arrow, according as the C-point is a triple or a singleton. Zero sectors give no arrow. This exhausts the local possibilities needed below.

## 3. Exhaustive finite search at two, three and four sources

Delete the $M$ sources from the tree. Each remaining component $D$ has $r$ internal edges and meets $k$ sources via the deleted edges. An individual source attaches at most once to $D$, since a second attachment would close a cycle. Contracting the components gives a bipartite tree on the sources and components. Hence
$$
 \sum_D (k-1)=M-1,\qquad \sum_D r=K. \tag{3}
$$
For the second equality, each arrow from a non-source ends at a non-source. If $N<12M$, (2) implies $K\le M-2$. For $M=2,3,4$ the component edge budgets are therefore respectively 0, 1, 2.

The program enumerates all such component shapes up to translation, rotation and reflection: a point, an edge, a straight two-edge path and a bent two-edge path. It tries every orientation of their edges and every subset of the exterior grid neighbours as possible attached sources, including the empty subset. Each selected source forces its four arrows. Reject competing arrows at one C or a cycle among the forced edges. Then test the complete four-spoke profile at **each site of the component** against the consecutive fans from §2. Any unseen neighbour sending or receiving an arrow here would either be an attached source already listed, or would belong to the same component. Thus the test loses no room. B-corner conditions and fan consistency among sites can only remove possibilities from this search. Singleton tiles do not create additional graph edges. This is the source-star and local tile-completion search projected onto the A fans, with necessity at each projection step.

| Internal edges $r$ | Shapes | Orientation and attachment trials | Pass the necessary tests | Greatest $k$ |
|---:|---:|---:|---:|---:|
| 0 | 1 | 16 | 5 | 1 |
| 1 | 1 | 128 | 16 | 2 |
| 2 | 2 | 1,536 | 24 | 2 |

For example, the straight three-site shape has eight exterior neighbours, and the bent one has seven. Together they contribute $4(2^8+2^7)=1536$ trials. The entries count labelled choices for each fixed shape, without further stabilizer reduction. All satisfy $k-1\le r$, so (3) would give $M-1\le K\le M-2$, impossible. This covers **all positions and all tile counts** under the respective side caps 23, 35 and 47. It uses no finite spatial window. The derived tile caps are respectively 25, 40 and 55. The counts are component profiles, not numbers of rooms or of global source placements.

**Whole-placement replay.** The second program, `placements.py`, adapts the minimal local repairs in the proof of Theorem 5.1. In the tree path between two sources with no intervening source, only its first and last arrows can have source tails. The path thus has length at most $K+2$. The graph joining sources at Manhattan distance at most $K+2$ in the rescaled grid is connected: take any tree path and break it at successive sources. To enumerate every possible source set, start with one site and add a neighbouring site of this distance graph in every possible way, reducing by translation and the eight square symmetries at each stage. This generates every connected set by an ordering of a spanning tree. Use the cap $M-2$ for $K$.

Start at each canonical placement with all four arrows at each source. Reject opposing arrows, undirected cycles and forests with more components than the remaining edge budget plus one. If some non-source profile has no consecutive fan, branch on every inclusion-minimal set of additional incident arrows that admits a fan there and fits the budget. Every completion contains such a repair. When all profiles admit a fan and the forest is disconnected, branch on each unused edge incident to any current site, in both orientations. Any connected extension has such an edge. A connected forest with admissible profiles would pass this necessary test. Equal arrow sets for the same placement need be explored only once since the number of arrows determines the remaining budget.

| Sources | Manhattan radius in rescaled grid | Canonical source placements | Distinct arrow states summed over placements | Passed |
|---:|---:|---:|---:|---:|
| 2 | 2 | 3 | 3 | 0 |
| 3 | 3 | 32 | 46 | 0 |
| 4 | 4 | 1,912 | 2,884 | 0 |

This second cover uses the tree lemma but does not use (3), the component table, or the general charging bound. The paper uses a larger sup-distance window. For positive controls the same program accepts the straight source placement at each equality budget $K=M-1$.

For equality the verifier constructs the tiles of the straight snakes from Appendix B.1 of the source. It confirms one boundary cycle and edge-connected interior and counts every interior lattice point, flat, and corner. The results $(M,T,f,N)$ are $(2,27,1,24),(3,42,2,36),(4,57,3,48)$.

## 4. Lower bound for arbitrary source count

Call a vertex with two incoming arrows a merge. All indegrees are at most two: an incoming arrow has just one incident sector at its spoke, and that spoke must bound the consecutive fan. A boundary fan has only two bounding rays. If $z_i$ counts sites of indegree $i$, the tree identity says $z_1+2z_2=z_0+z_1+z_2-1$. Therefore there are $z_2=z_0-1\ge M-1$ merges.

We assign to each merge a distinct arrow with a non-source tail. Say an arrow is *braced* if both grid edges perpendicular to it at its tail are present in the underlying tree, in either orientation. Every arrow leaving a source is braced.

* **Opposite incoming spokes.** These two partly occupied spokes bound the fan. Its sectors fill one of the half-planes between the spokes. The perpendicular axial ray inside this half-plane has both incident sectors, so it sends an outgoing arrow. Assign that arrow to the merge. It has a non-source tail, and both transverse edges at its tail are the incoming arrows, so it is braced.
* **Perpendicular incoming spokes.** At least one of the two incoming arrows is unbraced. Indeed, write the merge as $p$ and the tails as $p+a,p+b$ for perpendicular unit grid vectors $a,b$. If both arrows were braced, the first tail would be joined to $p+a+b$ in direction $b$, and the second tail to that same site in direction $a$. Together with the incoming arrows these edges would close a unit square, contradicting the tree lemma. Assign an unbraced incoming arrow (choose either if both qualify). Its tail cannot be a source.

Every assigned braced arrow is assigned by its tail, every assigned unbraced arrow by its head. No arrow can therefore be assigned by two different vertices. There are just $K$ arrows with non-source tails. This proves $K\ge z_2\ge M-1$. Substitution in (2) gives
$$
 N\ge 10M+2+2(M-1)=12M.
$$
The pinwheel at one source and the straight snakes of Proposition 6.4 at every $M\ge2$ attain this bound. This answers the minimum-side part of Question 3. It also gives $T\ge15M-3$ for the same model. The separate graph-realizability question in Question 3 is outside this argument.

## 5. Optical interpretation

Every side lies on an integer horizontal or vertical line or on $x\pm y=2j$. Its reflection acts by a signed coordinate permutation and an even integer translation, preserving the integer lattice and its even-even sublattice. Unfold a proposed finite reflected ray from one source to another. The straight displacement is $2(a,b)\ne(0,0)$ with integers $a,b$. With $g=\gcd(|a|,|b|)$, the point at fraction $1/(2g)$ has an integer offset $(a/g,b/g)$ with at least one odd coordinate. Folding back preserves membership in the complement of the even-even lattice. The ray must therefore meet a B or C of the room strictly before its endpoint. It is absorbed at that corner. This covers arbitrarily many reflections without a finite bounce cutoff.

The geometric definitions, known upper constructions and original censuses are from [de Winter and Tokarsky, §§2, 5, 6, 9, 10 and Appendix B](https://arxiv.org/html/2611.13226v1). The tree reduction, local search cover and charge argument above are the arguments submitted for independent checking.
