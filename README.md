# Thomassé’s directed path theorem in Lean 4

The public declarations are `Thomasse.strict_thomasse` and `Thomasse.thomasse`. The former classifies equality. The latter gives the original lower bound of \(2d\) edges. The host can be finite or infinite, and vertices may have infinite outdegree. The arc relation, degree condition, simple path and exceptional graphs are defined in the project. [Theorems](Thomasse.lean) · [Definitions](Thomasse/Basic.lean) · [Independent scope comparison](SCOPE.md)

## Reproduce the check

Use Lean 4.34.1 and the mathlib revision recorded in the Lake manifest. Run the following commands in this directory with Lake on the path.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The audit prints the transitive axioms of both public theorems. Each depends on `propext`, `Classical.choice` and `Quot.sound`. [Axiom queries](Audit.lean) · [Dependency lock](lake-manifest.json)

For a second check, run `lake env python verify.py` with Python 3.10 or later. This puts the 25 local source modules in dependency order and checks their declarations in a fresh Lean process importing only external dependencies. On 27 November 2026, Lean checked the combined source with warnings treated as errors and returned the same three axioms for each theorem. The receipt identifies the compiler and records the SHA-256 of every local module. [Verification script](verify.py) · [Verification receipt](verification.json)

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

The first commit contains the exact Lean project tree from source commit `a870322d54a07cf221442731460e459e4951b4e2`. It preserves both the author and committer timestamps of 5 December 2026 at 07:04:39 CET. The Lean verification recorded above took place on 27 November 2026.
