import Thomasse.Admission

namespace Thomasse.Marked

variable {α : Type*} [DecidableEq α]

def Eligible (arc : α → α → Prop) (L : Finset (Finset α)) (A : Finset α)
    (B : ℕ) (S : Finset α) : Prop :=
  ∃ y D, IsPacking arc L y D ∧ PackingOff A y D ∧ D.biUnion id = S ∧ packingOrder y D = B

def MaxEligible (arc : α → α → Prop) (L : Finset (Finset α)) (A : Finset α)
    (B : ℕ) (S : Finset α) : Prop :=
  Eligible arc L A B S ∧ ∀ S', Eligible arc L A B S' → S ⊆ S' → S' = S

def Enters (arc : α → α → Prop) (p : List α) (s : α) : Prop :=
  ∃ u, p.getLast? = some u ∧ arc u s

def Mark (arc : α → α → Prop) (S : Finset α) (y : List α) (s : α) : Prop :=
  s ∈ y ∨ s ∈ S ∧ Enters arc y s

/-- Conclusion of the marked-entrance lemma, quantified over both uses in Section 2. -/
def Obstruction (arc : α → α → Prop) (L : Finset (Finset α)) (N k : ℕ) : Prop :=
  ∀ {A S : Finset α} {B : ℕ} {s : α} {t y : List α} {D : Finset (Finset α)},
    (∀ u ∈ A, ∃ p, IsPath arc p ∧ p.head? = some u ∧ p.length = k ∧ p.toFinset ⊆ A) →
    N < B + k → MaxEligible arc L A B S →
    IsPacking arc L y D → PackingOff A y D → D.biUnion id = S → packingOrder y D = B →
    Mark arc S y s → IsPath arc t → k ≤ t.length → Disjoint t.toFinset (y.toFinset ∪ S) →
    (t.toFinset ⊆ A ∨ ∀ p G, IsPacking arc L p G → PackingOff A p G → packingOrder p G ≤ B) →
    ¬ Enters arc t s

end Thomasse.Marked
