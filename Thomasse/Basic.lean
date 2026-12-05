import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain

namespace Thomasse

variable {α : Type*}

/-- The asymmetric arc relation of an oriented graph, including loop exclusion. -/
def IsOriented (arc : α → α → Prop) : Prop :=
  ∀ ⦃u v⦄, arc u v → ¬ arc v u

/-- Vertex sequence of a nonempty simple directed path. -/
def IsPath (arc : α → α → Prop) (p : List α) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain arc

/-- The parameter counts edges. -/
def HasPath (arc : α → α → Prop) (edges : ℕ) : Prop :=
  ∃ p : List α, IsPath arc p ∧ p.length = edges + 1

/-- Finite distinct witnesses allow arbitrary, including infinite, outdegree. -/
def MinOut (arc : α → α → Prop) (d : ℕ) : Prop :=
  ∀ u, ∃ t : Finset α, t.card = d ∧ ∀ v ∈ t, arc u v

/-- A finite isolated regular tournament in the ambient oriented graph. -/
def IsRegularBlock (arc : α → α → Prop) (d : ℕ) (s : Finset α) : Prop :=
  s.card = 2*d+1 ∧
  (∀ u ∈ s, ∀ v ∈ s, u ≠ v → arc u v ∨ arc v u) ∧
  (∀ u ∈ s, ∃ t : Finset α, t.card = d ∧ ∀ v, v ∈ t ↔ v ∈ s ∧ arc u v) ∧
  (∀ u ∈ s, ∀ v, arc u v ∨ arc v u → v ∈ s)

/-- Every vertex lies in an isolated regular tournament of the specified order.
Completeness and isolation force two intersecting blocks to agree. -/
def Exceptional (arc : α → α → Prop) (d : ℕ) : Prop :=
  ∀ u, ∃ s : Finset α, u ∈ s ∧ IsRegularBlock arc d s

/-- The full statement, with equality described in numbers of edges. -/
def StrictStatement (arc : α → α → Prop) (d : ℕ) : Prop :=
  (HasPath arc (2*d+1) ∨ Exceptional arc d) ∧
  (Exceptional arc d → HasPath arc (2*d) ∧ ∀ n, HasPath arc n → n ≤ 2*d)

end Thomasse
