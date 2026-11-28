# Erdős–Gyárfás

This folder contains Lean 4 proof work about cycle lengths in finite simple graphs.
The mathematical results in the three supplied documents have checked Lean proofs.
These include both cycle intervals, the rank witnesses, the standalone spectral criterion, and the weighted cubic kernels.
The native subdivision example and the asymptotic conclusions also have checked proofs.
See the [source coverage](SourceCoverage.md) for the map from results to proofs.
The general Erdős–Gyárfás conjecture remains open.

## Problem statement

Let $G$ be a nonempty finite simple graph with minimum degree at least three.
Must $G$ contain a simple cycle of length $2^k$, for some integer $k\ge2$?

See [Erdős Problem 64](https://www.erdosproblems.com/64) for the statement and research links.
See [Erdős, 1997](https://doi.org/10.1016/S0012-365X(96)00173-2) for an original published source.
The required lengths are 4, 8, 16, and successive powers of two.

A graph has vertices and edges.
An edge joins two vertices.
A simple graph has no loops or repeated edges.
The degree of a vertex is the number of its neighbours.
A cubic graph has degree three at each vertex.
The original problem also includes graphs with larger degrees.

A walk is a sequence of adjacent vertices.
A return is a walk that ends at its first vertex.
A nonsimple return repeats a vertex before its last step.
A periodic return follows the same shorter return more than once.
A path repeats no vertex.
A simple cycle returns to its first vertex and repeats no other vertex.
The length of a walk or cycle is its number of edges.
The girth is the length of the shortest simple cycle.
A connected graph has a path between each pair of vertices.

A dyadic cycle has length $2^k$, where $k\ge2$.
A dyadic-free graph has no dyadic cycle.
The cycle rank of a graph is $|E|-|V|+\kappa$.
Here, $E$ is its edge set, $V$ is its vertex set, and $\kappa$ is its number of connected components.

A core is a connected subgraph with degree two or three at each vertex.
A proper core has a vertex of degree two.
A tree neighborhood consists of a core and trees attached at its degree-two vertices.

## Main statements

All logarithms below have base two.
Let $n$ be the number of vertices, and let $g$ be the girth.

### Prescribed even cycle lengths

Let the graph be cubic, with $n\ge64$.
Set $h=\lfloor(g-1)/2\rfloor$.
The checked result gives a simple cycle of each even integer length $q$ that satisfies

$$
q\ge2\log_2 n+4,
\qquad
2^{2h}>\frac92nq^2.
$$

The checked corollary assumes

$$
g\ge\log_2 n+2\log_2(\log_2 n)+9.
$$

It gives every even length in

$$
2\log_2 n+4\le q<\frac{16}{3}\log_2 n.
$$

This interval contains a power of two.
These statements permit disconnected graphs.

### An interval under a smaller girth bound

Let the graph be cubic, with $n\ge2^{64}$.
Set

$$
t=\log_2 n,\quad \ell=\log_2 t,\quad H=2\ell+2\log_2\ell+10.
$$

The checked result assumes

$$
g\ge\left\lceil4\ell+4\log_2\ell+22\right\rceil.
$$

It gives a simple cycle of every even integer length $q$ in $[tH,2tH]$.

### A small subgraph with a specified rank

Let the graph be connected and cubic.
Choose an integer $R\ge3$, with $n>2(R-1)$.
Set

$$
\begin{aligned}
t&=\log_2 n,&u&=\log_2(t+2),&c&=16(R-1)^2,\\
h&=\left\lceil4c\bigl(u+\log_2(u+2)+2\log_2(c+1)+10\bigr)\right\rceil,\\
W&=(4R-1)(2h+1),&q&=2^{\lceil\log_2(2ht)\rceil}.
\end{aligned}
$$

The checked result gives one of two outcomes.
The graph contains a simple cycle of length $q$.
Or it contains a connected subgraph of rank $R+1$ with at most $W$ edges.

For a dyadic-free graph, set

$$
R=\left\lfloor\left(\frac{t}{4096u}\right)^{1/3}\right\rfloor.
$$

Write $r(J)$ for the cycle rank of $J$.
If $u\ge20$ and $R\ge3$, the checked rank result gives a connected subgraph $J$ with

$$
|E(J)|<t,\qquad r(J)=R+1>\frac1{16}(t/u)^{1/3}.
$$

Another claim removes leaves and replaces degree-two chains with single edges.
The resulting cubic multigraph has $2R$ vertices and $3R$ edges.
A multigraph permits loops and repeated edges.
A loop contributes two to the degree.
Each new edge retains its chain length as a positive weight.
The weights preserve cycle lengths.
The resulting graph is the weighted cubic kernel.
The construction now has checked vertex counts, edge counts, degrees, connectivity, and positive integral lengths.
Their total equals the number of core edges.
Pruning preserves every simple cycle.
Each original cycle uses complete chains and retains its length after suppression.
The cycle correspondence is a bijection in both directions.
It preserves lengths, including loops and pairs of parallel edges in the kernel.
The logarithmic witness has total kernel length less than $t$ and no dyadic weighted cycle.

## Proof status

A Lean theorem contains a checked proof.
A definition with type `Prop` only specifies a statement.
[Statements.lean](Statements.lean) defines the main statements above, except the multigraph construction.
[PrescribedLengths.lean](PrescribedLengths.lean) proves `PrescribedEvenLengths` and `OriginalGirthCorollary`.
[EvenInterval.lean](EvenInterval.lean) proves `EvenCycleInterval`.
The rank statements have checked proofs in [SparseDichotomy.lean](SparseDichotomy.lean).
The logarithmic witness statement in that file covers the subgraph claim.
Its numerical bounds have checked proofs.
Its proof uses the checked sparse-rank dichotomy.
[KernelExtraction.lean](KernelExtraction.lean) also proves the full weighted kernel claim and its logarithmic witness corollary.

| File | Checked content |
| --- | --- |
| [Basic.lean](Basic.lean) | Cycle definitions, cycle length bounds, and cubic degree facts. |
| [Walks.lean](Walks.lean) | A nonbacktracking return contains a simple cycle. Short walks below the girth are paths. |
| [Counts.lean](Counts.lean) | A simple cycle exists if closed nonbacktracking walks outnumber the nonsimple ones. |
| [CyclicTrace.lean](CyclicTrace.lean) | The trace counts rooted cyclically nonbacktracking returns. A strict count comparison gives a simple cycle. |
| [RepeatedVertices.lean](RepeatedVertices.lean) | The count from cuts at repeated vertices and the uniform cubic bound for nonsimple cyclic returns. |
| [SimpleCycleMarking.lean](SimpleCycleMarking.lean) | The refined collision count marks a simple cycle of at most half the total length. |
| [Rank.lean](Rank.lean) | Cycle rank from non-tree edges, exact rank selection, and degree counts for connected graphs. |
| [SubgraphRank.lean](SubgraphRank.lean) | Rank and edge counts under injective graph maps, and exact rank selection in a subgraph. |
| [RootedTree.lean](RootedTree.lean) | Breadth-first spanning trees, their short root paths, and connectivity of induced balls. |
| [SparseWitness.lean](SparseWitness.lean) | Small subgraphs of exact rank from short tree paths, and the ball-rank bound under the no-witness assumption. |
| [CoreConstruction.lean](CoreConstruction.lean) | Rank monotonicity for connected subgraphs and existence of degree-two vertices under the core order and rank bounds. |
| [CycleClusters.lean](CycleClusters.lean) | Strict rank growth from a new cycle, short-cycle cluster bounds, disjoint cluster supports, and coverage of every short cycle. |
| [PathSubgraphs.lean](PathSubgraphs.lean) | Exact path counts, internal vertex degrees, and rank addition when connected subgraphs meet at one vertex. |
| [CoreMerging.lean](CoreMerging.lean) | Shortest connectors avoid other cores. A merger preserves the rank and edge bounds. |
| [CoreFamilies.lean](CoreFamilies.lean) | Core mergers preserve short-cycle coverage and increase edge support. A maximal family has no short connector. |
| [CoreNeighborhood.lean](CoreNeighborhood.lean) | Maximal core families have disjoint neighborhoods. Each core has degrees two or three and a degree-two vertex. |
| [RootedForest.lean](RootedForest.lean) | Parent edges preserve rank. Decreasing levels exclude cycles and give exactly one root in each forest component. |
| [CoreExpansion.lean](CoreExpansion.lean) | An extra neighborhood edge gives a short expansion. Its rank increases by one, and its minimum degree remains two. |
| [CoreBuffers.lean](CoreBuffers.lean) | Disjoint core buffers preserve rank. Removing core edges gives a forest with exactly one core vertex in each component. |
| [TreeLayers.lean](TreeLayers.lean) | Exact layer counts and total vertex counts in finite rooted trees with binary branches. |
| [BufferLayers.lean](BufferLayers.lean) | Cubic buffers have binary tree layers. Each attached tree has exactly $2^h$ vertices, including its core vertex. |
| [ShellSums.lean](ShellSums.lean) | Exact sums over tree layers, the adjacency eigenvector recurrence, and the bound from the Cauchy–Schwarz inequality. |
| [TreeTransfer.lean](TreeTransfer.lean) | The tree recurrence has checked growth and ratio bounds. Its finite geometric estimate retains the original constant. |
| [BufferEigenSums.lean](BufferEigenSums.lean) | The ambient adjacency equation gives the first two layer sums and their recurrence, including negative eigenvalues. |
| [ShellEnergy.lean](ShellEnergy.lean) | The layer matrices satisfy the energy and squared norm bounds for both signs of the adjacency term. |
| [BufferMass.lean](BufferMass.lean) | The squared eigenvector mass in a core is bounded by its buffer mass, with the original constant. |
| [CycleSums.lean](CycleSums.lean) | Each distinct cycle gives two oriented returns. The quadratic cycle sum has constant $3c/4$. |
| [CycleOrientations.lean](CycleOrientations.lean) | Each simple cycle has exactly two rooted orientations. Arbitrary length and vertex weights preserve this count. |
| [CycleCounting.lean](CycleCounting.lean) | Each undirected cycle of length $q$ gives exactly $2q$ rooted returns. The trace gives the exact cycle count. |
| [CycleTransport.lean](CycleTransport.lean) | Pulling cycles into a containing core preserves their length and squared vertex mass. |
| [ShortCycleSums.lean](ShortCycleSums.lean) | Both short-cycle spectral sums have checked proofs with the original constants. |
| [RankParameters.lean](RankParameters.lean) | The logarithmic radius, edge budget, rank bound, and corollary conditional on the sparse-rank dichotomy. |
| [CoreEnergy.lean](CoreEnergy.lean) | Short paths to degree-two vertices, matrix coercivity, the inverse norm bound, and exclusion of large positive real directed-edge eigenvalues. |
| [CoreWalkBounds.lean](CoreWalkBounds.lean) | Positive core resolvents, finite sums of native walk counts, and the uniform walk count bound in a proper core. |
| [CoreSeries.lean](CoreSeries.lean) | The core walk series converges in operator norm. Its norm and finite squared row sums satisfy the original bounds. |
| [FiniteMatrixResolvents.lean](FiniteMatrixResolvents.lean) | For every finite matrix, the resolvent series converges absolutely above the spectral radius and equals the inverse. |
| [PerronFrobenius.lean](PerronFrobenius.lean) | Every nonnegative real matrix of positive order has a nonnegative unit eigenvector at its spectral radius. |
| [GraphCore.lean](GraphCore.lean) | A connected graph is a tree or has a core of equal rank with singly rooted attached trees. |
| [KernelChains.lean](KernelChains.lean) | Maximal degree-two chains form path components. Each component has exactly two branch endpoints. |
| [WeightedKernel.lean](WeightedKernel.lean) | The connected cubic incidence multigraph has $2R$ vertices, $3R$ edges, and positive integral lengths with the original total. |
| [KernelCore.lean](KernelCore.lean) | Pruning a connected subcubic graph preserves rank and every simple cycle. |
| [KernelExpansion.lean](KernelExpansion.lean) | Expansion preserves the edge set of each original cycle. The sum of its chain lengths equals its cycle length. |
| [KernelCycles.lean](KernelCycles.lean) | Suppression and expansion give a bijection between simple cycles and connected two-regular kernel edge sets. |
| [KernelExtraction.lean](KernelExtraction.lean) | The complete weighted kernel extraction and logarithmic witness preserve cycle lengths and exclude dyadic weighted cycles. |
| [CoreForestWalks.lean](CoreForestWalks.lean) | Each nonbacktracking walk splits into tree paths and one core segment. Tree-only walks have smaller lengths at shared endpoints. |
| [CoreWalkPartition.lean](CoreWalkPartition.lean) | The finite walk partition has no squared cross terms. Each core segment bounds its corresponding ambient walk count. |
| [CoreForestLayers.lean](CoreForestLayers.lean) | Attached tree paths have their core depth. Each depth has at most a binary number of vertices. |
| [LocalCore.lean](LocalCore.lean) | Connected subgraphs of low rank have proper cores and satisfy the original walk-entry bound. |
| [BallWalkBounds.lean](BallWalkBounds.lean) | Ball-rank bounds give the local walk-entry and long-return estimates with the original constants. |
| [CoreWalkMoments.lean](CoreWalkMoments.lean) | Binary exit layers and the core series bound the squared contribution of core-using walks. |
| [LocalWalkMoments.lean](LocalWalkMoments.lean) | Ball-rank bounds give the full local second-moment estimate with the original constant. |
| [SparseSpectral.lean](SparseSpectral.lean) | Ball-rank bounds give the local weighted spectral moment and two-cutoff correlation. The spectral return bound also has a checked proof. |
| [ShortCycleCollisions.lean](ShortCycleCollisions.lean) | The short marked-cycle collision bound follows from the cycle mass and length sums. |
| [LongCycleCollisions.lean](LongCycleCollisions.lean) | Ball-rank, geometric, and cutoff estimates give the long marked-cycle bound with the original constants. |
| [SparseCollisionCertificate.lean](SparseCollisionCertificate.lean) | The combined collision bound gives the normalized error estimate and the numerical lower bound for the cycle count. |
| [ForestCounts.lean](ForestCounts.lean) | A finite forest has one fewer edge than vertices in each connected component. |
| [BufferRank.lean](BufferRank.lean) | Singly rooted forest buffers preserve core rank. |
| [SpectralCycleCriterion.lean](SpectralCycleCriterion.lean) | Ball-rank bounds and disjoint forest buffers give the standalone spectral cycle criterion. |
| [SparseCutoffs.lean](SparseCutoffs.lean) | The chosen cutoff satisfies the reciprocal gap, finite-power bounds, and trace-error bound. Radius and length bounds also hold. |
| [SparseErrorBounds.lean](SparseErrorBounds.lean) | The original radius and decay estimates give the strict error bound $E<1/1024$. |
| [SparseDichotomy.lean](SparseDichotomy.lean) | The sparse-rank dichotomy, logarithmic rank witness, and numerical cycle-count bound have checked proofs. |
| [TracePolynomials.lean](TracePolynomials.lean) | Root-power formulas, the doubling identity, and the scalar even-length lower bound. |
| [TraceBounds.lean](TraceBounds.lean) | The exact even-trace identity and the trace lower bound from a sum of squares. |
| [PrescribedLengths.lean](PrescribedLengths.lean) | Prescribed even cycle lengths, the interval endpoint, the corollary, and its power-of-two cycle. |
| [NonbacktrackingMatrix.lean](NonbacktrackingMatrix.lean) | Directed-edge matrices and their incidence equations. |
| [IharaBass.lean](IharaBass.lean) | The Ihara–Bass determinant identity for every finite simple graph and every real scalar, including 1 and −1. |
| [MatrixTracePowers.lean](MatrixTracePowers.lean) | Every finite real or complex matrix has the trace-of-powers formula, including algebraic multiplicities. |
| [TraceSpectrum.lean](TraceSpectrum.lean) | The cubic directed-edge trace formula holds at every natural-number power, including odd powers and repeated roots. |
| [CoreSpectralRadius.lean](CoreSpectralRadius.lean) | The full complex spectral radius of a proper core is below the original cutoff. |
| [SubdivisionGraph.lean](SubdivisionGraph.lean) | The native subdivision has 16 vertices, 18 edges, four branch vertices, and twelve vertices of degree two. |
| [SubdividedK4.lean](SubdividedK4.lean) | The connected subdivision has rank three, four 9-cycles, three 12-cycles, and no dyadic cycle. |
| [SubdivisionKernel.lean](SubdivisionKernel.lean) | The complete four-vertex kernel has length three on every edge and a length-preserving cycle bijection. |
| [SparseAsymptotics.lean](SparseAsymptotics.lean) | The uniform budget bound and eventual logarithmic rank growth have checked proofs. |
| [NonbacktrackingSpectrum.lean](NonbacktrackingSpectrum.lean) | The cubic characteristic polynomial and its full complex root multiset give every eigenvalue with its algebraic multiplicity. |
| [WalkCounting.lean](WalkCounting.lean) | Directed-edge matrix powers count the native nonbacktracking graph walks. |
| [WalkMatrices.lean](WalkMatrices.lean) | The matrix recurrence and the equality between polynomial entries and walk counts. |
| [ShortWalks.lean](ShortWalks.lean) | Short-walk uniqueness and the absence of positive-length returns below the girth. |
| [WalkBounds.lean](WalkBounds.lean) | Exact cubic walk totals, the girth-dependent return bound, and the local moment identity. |
| [Polynomials.lean](Polynomials.lean) | Walk-polynomial recurrence, parity, real-root formula, and real-root bounds. |
| [PolynomialBounds.lean](PolynomialBounds.lean) | Uniform polynomial bounds on the whole spectral interval, including its boundary points. |
| [Spectral.lean](Spectral.lean) | The adjacency eigenbasis, spectral weights, return estimates, and the local spectral moment bound. |
| [SpectralTrace.lean](SpectralTrace.lean) | The trace bound for large eigenvalues and the contribution from the eigenvalue three. |
| [SpectralCorrelation.lean](SpectralCorrelation.lean) | The local correlation estimate for two cutoffs, including zero spectral weight. |
| [IntervalCertificate.lean](IntervalCertificate.lean) | A finite numerical certificate gives a simple cycle through the checked graph counts and spectral estimates. |
| [AdaptiveParameters.lean](AdaptiveParameters.lean) | Cutoff bounds, exact exponential cancellation, girth rounding, and the small trace error. |
| [GeometricError.lean](GeometricError.lean) | Finite geometric sums and exact constants bound the adaptive exponential error. |
| [IntervalAnalysis.lean](IntervalAnalysis.lean) | Derivative formulas, convexity, normalization, and exact endpoint comparisons for the interval certificate. |
| [EvenInterval.lean](EvenInterval.lean) | Every even cycle length in the stated interval under the smaller girth bound. |
| [Correlation.lean](Correlation.lean) | The weighted correlation inequality, including zero total weight. |
| [Parameters.lean](Parameters.lean) | Girth rounding, power-of-two rounding, and the power-of-two interval argument. |
| [Certificates.lean](Certificates.lean) | Exact endpoint comparisons and the final algebraic cycle-count bound. |
| [Checks.lean](Checks.lean) | Boundary cases for empty graphs, dyadic lengths, closing reversals, and periodic returns. |

A nonbacktracking walk does not reverse an edge at the next step.
For a closed walk, this rule can also apply across the last and first edges.
[Counts.lean](Counts.lean) applies that closing rule.
It retains the first vertex and the direction of each walk.
The polynomial matrix entries equal the counts of internally nonbacktracking graph walks.
The matrix trace equals the number of rooted, oriented, cyclically nonbacktracking returns of each length at least three.

The Ihara–Bass determinant identity now has a checked proof.
Its full description of the cubic directed-edge eigenvalues now has a checked proof, including algebraic multiplicities.
The supplied general Perron–Frobenius existence statement now has a checked proof.
The finite matrix resolvent statement now has a checked proof for real and complex matrices.
A nonnegative matrix has no negative entries.
That statement gives a nonnegative eigenvector at the spectral radius.
The spectral radius is the largest absolute value of the matrix eigenvalues.
The characteristic polynomial of a matrix $M$ is $\det(xI-M)$, where $I$ is the identity matrix.
The algebraic multiplicity counts each occurrence of an eigenvalue among this polynomial's roots.
The norm of a unit vector is one.
An eigenvalue describes how a matrix scales an eigenvector.
An eigenvector is a nonzero vector that a matrix scales by one number.
An eigenbasis is a basis of eigenvectors.
An adjacency matrix has entry one for adjacent vertices and zero for all other vertex pairs.
The adjacency eigenbasis now gives checked spectral weights and local moment estimates.
The girth-dependent return bound and the local moment identity now have checked proofs.
The repeated-vertex counting estimate now has a checked proof.
It uses the shorter return length and permits periodic walks.
The uniform cubic bound also has a checked proof:

$$
D_q\le\frac94nq^2\,2^{q-2h}.
$$

Here, $D_q$ counts nonsimple cyclically nonbacktracking returns with a specified first vertex and direction.
The trace lower bound now has a checked proof.
It uses the incidence identities, a polynomial doubling identity, and the Cauchy–Schwarz inequality.
This proof does not require matrix diagonalization.
The polynomial bounds for small eigenvalues now have checked proofs, including the repeated-root boundary points.
Their use in the return estimates now has checked proofs.
The trace estimate from the large eigenvalues also has a checked proof.
The correlation estimate now has a checked proof, including zero total spectral weight.
The finite cycle certificate now has a checked proof.
The adaptive parameters satisfy that certificate's numerical inequality with a checked proof.
Their cutoff bounds, exponential cancellation, and small trace error now have checked proofs.
The finite geometric error bound also has a checked proof.
Its adaptive exponential bound has a checked proof with exact constants.
The resulting smaller-girth cycle interval now has a checked proof.
The refined collision count now permits a simple marked cycle of at most half the total length.
The core matrix coercivity and inverse norm bound now have checked proofs.
The core walk resolvent has a checked rational formula.
Finite core walk sums and their uniform count bound also have checked proofs.
The ball-rank bound now has a checked proof under the no-witness assumption.
The short-cycle cluster bounds and disjointness now have checked proofs.
A cluster support is the union of short cycles connected through shared vertices.
Here, a short cycle has length at most the specified limit $L$.
A buffer contains a core and every vertex within the specified graph distance.
The checked buffer construction removes the core edges.
The remaining graph is a forest.
A forest has no simple cycle.
Each forest component contains exactly one core vertex.
A child is the next vertex farther from the core.
The degree-two core vertex has one child.
Each other vertex before the boundary has two children.
Each attached tree has $2^{j-1}$ vertices at positive depth $j\le h$.
It has $2^h$ vertices, including its degree-two core vertex.
These counts give a checked lower bound for each buffer's number of vertices.
The eigenvector mass bound in each buffer now has a checked proof.
The proof permits positive and negative eigenvalues.
Both short-cycle spectral sums now have checked proofs.
The local ball-entry estimate and the long-return estimate now have checked proofs.
The local second-moment estimate now has a checked proof.
The local weighted spectral moment and the two-cutoff correlation now have checked proofs.
The short marked-cycle collision estimate now has a checked proof.
The long marked-cycle estimate now has a checked proof under its explicit cutoff inequalities.
The final normalization and conditional cycle certificate now have checked proofs.
The numerical lower bound for the number of undirected simple cycles also has a checked proof.
The chosen cutoff inequalities and trace-error bound now have checked proofs.
The final error bound now has a checked proof with the original constant $1/1024$.
The sparse-rank dichotomy and logarithmic rank witness now have unconditional checked proofs.
The full weighted kernel extraction and its cycle correspondence now have checked proofs.
The core walk series now has a checked convergence proof in operator norm.
Its operator norm is at most $3c/2$.
Its finite normalized squared row sums are at most $(3c/2)^2$.
The connected core construction now preserves rank and gives singly rooted attached trees.
The walk decomposition through these trees now has a checked proof.
Tree-only walks and core-using walks cannot have the same endpoint at the same length.
Let $W_j(v,w)$ count nonbacktracking walks of length $j$ from $v$ to $w$.
Under the same no-witness hypothesis, set $b=2-1/c$.
These local bounds also follow directly when every induced ball of radius $h$ has cycle rank at most $R$.
For $h\ge1$ and $j\ge h+1$, the checked local bounds are

$$
W_h(v,w)\le\frac{3c}{2}b^h,\qquad
\sum_w W_h(v,w)^2\le\left(\frac{9c^2}{4}+\frac32\right)b^{2h},\qquad
W_j(v,v)\le\frac{9c}{4}2^j(b/2)^h.
$$

Use the prescribed values of $c,h,q,W$ from the rank dichotomy.
Assume no connected subgraph has rank $R+1$ and at most $W$ edges.
Write $c_q$ for the number of undirected simple cycles of length $q$.
Set

$$
\begin{aligned}
a&=(b/2)^h,&\eta&=2n\,2^{-q/2},\\
E&=16c^2q^2a^2+64cqa^2+\frac{9c}{4}q^2a
  +12c^3q\,2^{-h}+3c(2R-1)\frac qn\,2^{-h}.
\end{aligned}
$$

The checked proof gives $\eta<1/8$, $E<1/1024$, and

$$
c_q\ge\frac{(1-\eta-E)2^q}{2q}>0.
$$

The graph for the buffer mass estimate is finite, simple, and cubic.
Let $K$ be a proper core with rank at most $R\ge3$.
Let $N_h(K)$ be its induced buffer, with the same rank as $K$.
An induced buffer includes all edges whose endpoints lie in the buffer.
Let $A$ be the ambient adjacency matrix, and let $A\varphi=\lambda\varphi$.
The squared mass on a vertex set $S$ is $\|\varphi_S\|^2=\sum_{v\in S}\varphi(v)^2$.
Set

$$
c=16(R-1)^2,\qquad \beta=\frac{|\lambda|+\sqrt{\lambda^2-8}}2.
$$

If $|\lambda|>2\sqrt2$ and $\beta\ge2-1/c$, the checked proof gives

$$
\|\varphi_K\|^2\le c^2\left(\frac2{\beta^2}\right)^h\|\varphi_{N_h(K)}\|^2.
$$

Let $\mathcal C_h$ contain all simple cycles of length at most $2h+1$.
Write $|C|$ for the number of edges in a cycle $C$.
Use $\|\varphi\|^2$ for the squared mass on all vertices.
The graph is connected.
Let $R\ge3$ and $h\ge1$, with $n>2(R-1)$.
Set $W=(4R-1)(2h+1)$.
Assume no connected subgraph has rank $R+1$ and at most $W$ edges.
The checked short-cycle bounds are

$$
\sum_{C\in\mathcal C_h}\beta^{-|C|}\|\varphi_C\|^2
\le\frac{3c^3}{4}\left(\frac2{\beta^2}\right)^h\|\varphi\|^2,
\qquad
\sum_{C\in\mathcal C_h}|C|\beta^{-|C|}
\le\frac{3c}{4}(2R-1)n\,2^{-h}.
$$

The second bound also holds for every $\beta\in[2-1/c,2]$.

## Check the proofs

Install [Lean through elan](https://lean-lang.org/install/).
Use a terminal in the repository root, one level above this folder.
Prepare the local build folder.
Run these commands:

```sh
mkdir -p Temp
printf '/Temp/\nAGENTS.md\n' >> .git/info/exclude
cp ErdosGyarfas/lakefile.lean Temp/lakefile.lean
printf 'leanprover/lean4:v4.19.0\n' > Temp/lean-toolchain
cd Temp
lake update
lake exe cache get
lake build
lake env lean ../ErdosGyarfas/ProofAudit.lean
```

The tracked [Lake configuration](lakefile.lean) fixes the mathlib revision.
The commands put the toolchain file, dependency lock file, and build output in `Temp/`.
The proof audit checks actual transitive dependencies.
It rejects proof gaps, project axioms, and compiler-based proof evaluation.
It permits Lean's standard foundations: `propext`, `Classical.choice`, and `Quot.sound`.
A successful check covers every imported proof and its transitive proof dependencies.
The [source coverage](SourceCoverage.md) records the supplied mathematical results.

The local audit test script stays in `Temp/` because the public repository permits only Lean and Markdown files.
Run `python3 Temp/test-proof-audit.py` from the repository root if that local script is present.
This test inserts a proof gap, an axiom, and compiler-based evaluation into separate temporary files.
The test checks that the audit rejects each file.

The source documents are:

- *Prescribed even cycle lengths in cubic graphs*
- *A cubic girth bound for even cycle intervals*
- *Sparse Rank Witnesses for Dyadic-Free Cubic Graphs*

Their mathematical results have checked Lean proofs.
The standalone spectral criterion uses the original ball-rank and forest-buffer assumptions.
The trace-of-powers identity applies to every finite real or complex square matrix.
It counts roots with algebraic multiplicity and requires no diagonalization.
The native subdivided complete graph has 16 vertices, 18 edges, and rank three.
It has exactly four cycles of length nine and three cycles of length twelve.
It has no other simple cycle.
Its connected cubic kernel has four vertices and six edges, each with length three.
The kernel cycle bijection preserves weighted lengths.
The unweighted kernel has a cycle of length four.
The budget bound holds uniformly for $n\ge4$ and $R\ge3$:

$$
W\le12312R^3\bigl(\log_2\log_2 n+\log_2R\bigr).
$$

For all sufficiently large orders, the logarithmic witness satisfies the stated parameter hypotheses automatically.
One fixed positive constant bounds its rank below by a multiple of

$$
\left(\frac{\log_2 n}{\log_2\log_2 n}\right)^{1/3}.
$$

Its edge count is less than $\log_2 n$.
These proofs establish the supplied conditional graph results.
They do not establish the general conjecture.

The README uses short sentences and defined technical names for the mathematical terms.
