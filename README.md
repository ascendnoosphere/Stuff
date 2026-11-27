# Conjectures and problems

This repository contains Lean 4 proof work for mathematical problems.
Each problem has a folder with its name.
Start with [Erdős–Gyárfás](ErdosGyarfas/README.md).

The formalization is incomplete.
Lean checks the helper theorems in this repository.
The main cycle and rank results still need Lean proofs.

## Erdős–Gyárfás problem

Let $G$ be a nonempty finite simple graph with minimum degree at least three.
Must $G$ contain a simple cycle of length $2^k$, for some integer $k\ge2$?

See [Erdős Problem 64](https://www.erdosproblems.com/64) for the problem statement and research links.
See [Erdős, 1997](https://doi.org/10.1016/S0012-365X(96)00173-2) for an original published source.

A graph has vertices and edges.
An edge joins two vertices.
A simple graph has no loops or repeated edges.
The degree of a vertex is the number of its neighbours.
A simple cycle returns to its first vertex and repeats no other vertex.
Its length is its number of edges.
The required lengths are 4, 8, 16, and successive powers of two.

The [ErdosGyarfas](ErdosGyarfas/README.md) folder contains the definitions, checked helper proofs, and precise main statements.
The statements alone do not prove the problem or the main results.

## Check the code

Install [Lean through elan](https://lean-lang.org/install/).
Use a terminal in the repository root.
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

The project uses Lean 4.19.0 and the fixed mathlib revision in [lakefile.lean](ErdosGyarfas/lakefile.lean).
The `lake update` command creates a local dependency lock file.
The `lake exe cache get` command downloads compiled mathlib files.
The build checks all proof modules that [All.lean](ErdosGyarfas/All.lean) imports.
It also checks the proof audit.
The last command checks the transitive dependencies of the imported proofs.
It rejects proof gaps, project axioms, and compiler-based proof evaluation.
It permits only Lean's standard foundations: `propext`, `Classical.choice`, and `Quot.sound`.
These are the standard assumptions of Lean and mathlib.
This project does not claim independence from those foundations.

A successful check confirms the implemented helper proofs.
It does not confirm proofs of the unproved main statements.
See the [proof status](ErdosGyarfas/README.md#proof-status) before you use a result.

The public root contains only `README.md` and problem folders.
Each problem folder contains only tracked `.lean` and `.md` files.
Other files stay in `Temp/`.
This includes source documents, the dependency lock file, and the `.lake/` build folder.
Local Git exclusion rules ignore `Temp/` and the `AGENTS.md` instruction file.
The source documents are not necessary to build the Lean code.
