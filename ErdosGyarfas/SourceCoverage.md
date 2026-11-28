# Source coverage

This file maps the supplied source results to their Lean proofs.
The [folder README](README.md) defines the graph terms and states the main hypotheses.
The source titles identify the supplied documents.
The original Erdős–Gyárfás conjecture remains a separate open problem.
See [Erdős Problem 64](https://www.erdosproblems.com/64) for its statement.

## Prescribed even cycle lengths in cubic graphs

| Source result | Lean proof |
| --- | --- |
| Prescribed even cycle lengths | [PrescribedLengths.lean](PrescribedLengths.lean), `prescribedEvenLengths` |
| Original girth condition and power-of-two cycle | [PrescribedLengths.lean](PrescribedLengths.lean), `originalGirthCorollary` |
| Directed-edge trace counts and cycle counts | [CyclicTrace.lean](CyclicTrace.lean) and [CycleCounting.lean](CycleCounting.lean) |
| Determinant identity and spectrum | [IharaBass.lean](IharaBass.lean), [NonbacktrackingSpectrum.lean](NonbacktrackingSpectrum.lean), and [TraceSpectrum.lean](TraceSpectrum.lean) |
| Girth-dependent return and repeated-vertex bounds | [WalkBounds.lean](WalkBounds.lean) and [RepeatedVertices.lean](RepeatedVertices.lean) |
| Trace lower bound and exact endpoint comparisons | [TraceBounds.lean](TraceBounds.lean), [Parameters.lean](Parameters.lean), and [Certificates.lean](Certificates.lean) |

## A cubic girth bound for even cycle intervals

| Source result | Lean proof |
| --- | --- |
| Every even length in the stated interval | [EvenInterval.lean](EvenInterval.lean), `evenCycleInterval` |
| Walk polynomials and spectral bounds | [Polynomials.lean](Polynomials.lean), [PolynomialBounds.lean](PolynomialBounds.lean), and [Spectral.lean](Spectral.lean) |
| Weighted moments, correlations, and trace ratios | [SpectralCorrelation.lean](SpectralCorrelation.lean) and [SpectralTrace.lean](SpectralTrace.lean) |
| Finite cycle certificate | [IntervalCertificate.lean](IntervalCertificate.lean) |
| Adaptive cutoff and exact cancellation | [AdaptiveParameters.lean](AdaptiveParameters.lean) |
| Geometric sum and final endpoint estimates | [GeometricError.lean](GeometricError.lean) and [IntervalAnalysis.lean](IntervalAnalysis.lean) |

## Sparse Rank Witnesses for Dyadic-Free Cubic Graphs

A numbered entry below identifies a result within this source title.
Each entry also describes the mathematical result.

| Source result | Lean proof |
| --- | --- |
| Theorem 1: sparse-rank dichotomy | [SparseDichotomy.lean](SparseDichotomy.lean), `sparseRankDichotomy` |
| Lemma 2: determinant identity and cubic spectrum | [IharaBass.lean](IharaBass.lean), [NonbacktrackingSpectrum.lean](NonbacktrackingSpectrum.lean), and [TraceSpectrum.lean](TraceSpectrum.lean) |
| Lemma 3: even trace bounds | [TraceBounds.lean](TraceBounds.lean) and [SpectralTrace.lean](SpectralTrace.lean) |
| Lemma 4: walk polynomials | [WalkMatrices.lean](WalkMatrices.lean), [WalkCounting.lean](WalkCounting.lean), and [PolynomialBounds.lean](PolynomialBounds.lean) |
| Lemma 5: repeated-vertex marking | [SimpleCycleMarking.lean](SimpleCycleMarking.lean) |
| Lemma 6: rank of a ball | [SparseWitness.lean](SparseWitness.lean) |
| Lemma 7: cluster support size | [CycleClusters.lean](CycleClusters.lean) |
| Lemma 8: disjoint core buffers | [CoreFamilies.lean](CoreFamilies.lean), [CoreNeighborhood.lean](CoreNeighborhood.lean), and [CoreBuffers.lean](CoreBuffers.lean) |
| Proposition 9: standalone spectral cycle criterion | [SpectralCycleCriterion.lean](SpectralCycleCriterion.lean), `spectral_cycle_criterion` |
| Lemma 10: core matrix coercivity | [CoreEnergy.lean](CoreEnergy.lean) |
| Lemma 11: finite matrix resolvents and a nonnegative eigenvector at the spectral radius | [FiniteMatrixResolvents.lean](FiniteMatrixResolvents.lean) and [PerronFrobenius.lean](PerronFrobenius.lean) |
| Lemma 12: core walk series and cycle sum | [CoreWalkBounds.lean](CoreWalkBounds.lean), [CoreSeries.lean](CoreSeries.lean), [CoreSpectralRadius.lean](CoreSpectralRadius.lean), and [CycleSums.lean](CycleSums.lean) |
| Lemma 13: eigenvector mass in a tree buffer | [BufferMass.lean](BufferMass.lean) |
| Lemma 14: two short-cycle sums | [ShortCycleSums.lean](ShortCycleSums.lean) |
| Lemma 15: walk-entry and second-moment bounds | [BallWalkBounds.lean](BallWalkBounds.lean) and [LocalWalkMoments.lean](LocalWalkMoments.lean) |
| Short and long collision estimates | [ShortCycleCollisions.lean](ShortCycleCollisions.lean) and [LongCycleCollisions.lean](LongCycleCollisions.lean) |
| Error normalization, numerical constants, and cycle count | [SparseCollisionCertificate.lean](SparseCollisionCertificate.lean), [SparseCutoffs.lean](SparseCutoffs.lean), and [SparseErrorBounds.lean](SparseErrorBounds.lean) |
| Lemma 16: weighted cubic kernel extraction and cycle bijection | [KernelExtraction.lean](KernelExtraction.lean), `extract_weighted_cubic_kernel` |
| Remark 17: native 16-vertex subdivision, all seven cycles, and weighted kernel | [SubdividedK4.lean](SubdividedK4.lean) and [SubdivisionKernel.lean](SubdivisionKernel.lean) |
| Corollary 18: logarithmic witness and its weighted kernel | [SparseDichotomy.lean](SparseDichotomy.lean) and [KernelExtraction.lean](KernelExtraction.lean), `logarithmic_weighted_kernel` |
| Asymptotic budget and rank growth | [SparseAsymptotics.lean](SparseAsymptotics.lean) |

The Lean proofs can use a different argument from the source proofs.
For example, the matrix resolvent proof uses a spectral-radius limit instead of a Jordan basis.
The cubic trace proof uses incidence identities and adjacency eigenvectors.
[MatrixTracePowers.lean](MatrixTracePowers.lean) also proves the general trace-of-powers identity.
Its dimension induction removes one eigenvector at each step and retains algebraic multiplicities.
These changes retain the mathematical conclusions and their hypotheses.
The finite subdivision checks use proof terms that Lean's kernel checks.
They do not use compiler-based proof evaluation.
