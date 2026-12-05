import Thomasse.Admission

namespace Thomasse

variable {α : Type*} [DecidableEq α]

/-- Data produced by the first application of the marked-entrance lemma.
The second application may enlarge the union of residual cycles. -/
structure FirstRegion (arc : α → α → Prop) (L : Finset (Finset α)) (N k d : ℕ) where
  U : Finset α
  M : Finset α
  D : Finset (Finset α)
  y : List α
  pack : IsPacking arc L y D
  offU : PackingOff U y D
  large : N - k < packingOrder y D
  nonempty : U.Nonempty
  boundary : M ⊆ D.biUnion id
  small : M.card ≤ d
  lower : N - (D.biUnion id).card - k ≤ d - M.card
  exits : ∀ u ∈ U, ∀ v, arc u v → v ∈ U ∨ v ∈ M
  strong : ∀ C ⊆ U, C.Nonempty → C ≠ U → ∃ c ∈ C, ∃ v ∈ U, v ∉ C ∧ arc c v
  starts : ∀ u ∈ U, ∃ t : List α, IsPath arc (u::t) ∧ (u::t).length = k ∧ (u::t).toFinset ⊆ U
  enters : ∀ m ∈ M, ∃ t : List α, ∃ hp : IsPath arc t,
    k ≤ t.length ∧ t.toFinset ⊆ U ∧ arc (t.getLast hp.1) m

end Thomasse
