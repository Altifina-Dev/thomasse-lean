# Thomassé’s directed path theorem in Lean 4

If every vertex of a nonempty oriented graph has at least $d$ out-neighbours, the graph contains a directed path of $2d$ edges with no repeated vertex. This is the bound Thomassé asked about in 2005. The Lean theorem `Thomasse.thomasse` proves it for every nonnegative integer $d$, for both finite and infinite graphs. [Original question](https://www.sfu.ca/~mohar/Problems/P0501Oberwolfach1.html) · [Lean theorems](Thomasse.lean)

The stronger theorem, `Thomasse.strict_thomasse`, determines exactly when one more edge is possible. There is a directed path of $2d+1$ edges unless the graph is a disjoint union of regular tournaments on $2d+1$ vertices. In each such tournament every pair of vertices is joined in one direction, each vertex has exactly $d$ out-neighbours, and a longest path visits all $2d+1$ vertices. [Definitions](Thomasse/Basic.lean) · [Scope of the formalization](SCOPE.md)

This Lean formalization follows the 27 November 2026 draft of [*Equality in Thomassé’s directed path bound*](manuscript/strict_thomasse_v2.pdf). The November proof and its internal mathematical checks used OpenAI GPT-6 under human guidance at Altifina Discovery Lab.

## Reproduce the check

Use Lean 4.34.1 and the mathlib revision recorded in the Lake manifest. Run the following commands in this directory with Lake on the path.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The audit prints the transitive axioms of both public theorems. Each depends on `propext`, `Classical.choice` and `Quot.sound`. [Axiom queries](Audit.lean) · [Dependency lock](lake-manifest.json)

For a second check, run `lake env python verify.py` with Python 3.10 or later. The script puts all 25 local source modules in dependency order and checks their declarations in a fresh Lean process that imports only external dependencies. The verification receipt records the compiler version, the SHA-256 of each module and the three axioms reported for each theorem. [Verification script](verify.py) · [Verification receipt](verification.json)

## Proof map

| Mathematical step | Lean source |
| --- | --- |
| Traverse a regular tournament from a prescribed vertex and classify paths in exceptional graphs | [Tournament](Thomasse/Tournament.lean) |
| Find a finite induced host retaining the degree bound and reduce to a minimal strong counterexample | [Finite core](Thomasse/FiniteCore.lean) · [Transfer](Thomasse/Reduction.lean) · [Induction](Thomasse/Strong.lean) |
| Choose the critical cycle or singleton and remove it from the first larger packing | [Admission](Thomasse/Admission.lean) |
| Rotate the path and residual cycles on their fixed support, and count forbidden targets | [Rotations](Thomasse/Rotations.lean) · [Suffix cut](Thomasse/RotationSuffix.lean) |
| Grow the packing while retaining the two incoming paths, then apply the count at a maximal support | [Marked states](Thomasse/Marked.lean) · [Terminal path](Thomasse/MarkedTerminal.lean) · [Entrance lemma](Thomasse/NoEntrance.lean) |
| Apply the entrance lemma twice and find the closed region in which every vertex ends a sufficiently long path | [First region](Thomasse/FirstExterior.lean) · [Second application](Thomasse/SecondExterior.lean) · [Closed region](Thomasse/EndRegion.lean) |
| Apply induction inside both regions, obtain equality, and insert the tournament | [Degree bounds](Thomasse/InductiveBounds.lean) · [Equality](Thomasse/Finish.lean) · [Splice](Thomasse/Splice.lean) |

## Repository history

The project’s build and audit records date the Lean verification to **27 November 2026**. On **5 December 2026 at 07:15:38 CET**, GitHub recorded the push of source commit `a870322d54a07cf221442731460e459e4951b4e2` to the private research repository. The first commit here preserves the exact Lean directory from that commit and its author and committer timestamps of 07:04:39 CET that day.
