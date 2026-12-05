import Thomasse.TerminalJoin
import Thomasse.Marked

namespace Thomasse.Marked

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

/-- At a maximal support the exterior prefix provides exactly the two suffix
bounds needed for the terminal count, for every representation of that support. -/
theorem State.terminalPath {L : Finset (Finset α)} {A S F R Q : Finset α} {B N k : ℕ}
    {t y : List α} {s v : α} (st : State arc L A S B t s F y)
    (maximal : ∀ F' y', State arc L A S B t s F' y' → F'.card ≤ F.card)
    (orient : IsOriented arc) (longer : ∀ C, IsCycleSupport arc C → k < C.card → C ∈ L)
    (stretch : ∀ u ∈ A, ∃ q, IsPath arc q ∧ q.head? = some u ∧ q.length = k ∧ q.toFinset ⊆ A)
    (bound : PackingBound arc N L) (large : N < B+k) (maxS : MaxEligible arc L A B S)
    (ht : IsPath arc t) (te : Enters arc t s) (tl : k ≤ t.length)
    (caseT : t.toFinset ⊆ A ∨ ∀ p G, IsPacking arc L p G → PackingOff A p G → packingOrder p G ≤ B)
    {p D} (h : IsPacking arc L p D) (eqF : support p D = F) (start : p.head h.path.1 = s)
    (last : p.getLast h.path.1 = v) (sQ : s ∈ Q)
    (next : ∀ i (hi : i+1 < p.length), p[i] ∈ R → p[i+1] ∈ Q)
    (onF : ∀ w ∈ F, arc v w → w ∉ Q → w ∈ p)
    (onP : ∀ i (hi : i < p.length), arc v p[i] → p[i] ∉ Q → p.length ≤ i+k) :
    Nonempty (Rotation.TerminalPath arc F R Q k (N-k-F.card) v) := by
  have sub : p.toFinset ⊆ F := eqF ▸ Finset.subset_union_left
  have hd : p.head? = some s := by rw [List.head?_eq_some_head h.path.1,start]
  have en (w : α) (edge : arc v w) : Enters arc p w :=
    ⟨v, by rw [List.getLast?_eq_some_getLast h.path.1,last],edge⟩
  obtain ⟨j,hj,hjs⟩ := st.enters
  have join : arc (y.getLast st.path.1) (p.head h.path.1) := by
    have eqj : y.getLast st.path.1 = j := by
      simpa only [List.getLast?_eq_some_getLast st.path.1, Option.some.injEq] using hj
    simpa only [eqj,start] using hjs
  apply Rotation.terminal_from_join st.path h.path (st.prefixOffF.mono_right sub) join
    start last sQ sub next onF (fun w edge hw => st.exterior maximal stretch bound large
      ht te tl caseT h hd eqF (en w edge) hw) onP
  intro i hi edge
  let tail := y.drop (i+1)
  have split : y = y.take i ++ y[i] :: tail :=
    (List.take_append_drop i y).symm.trans (by rw [List.drop_eq_getElem_cons hi])
  have st' : State arc L A S B t s F (y.take i ++ y[i] :: tail) := split ▸ st
  have ret := st'.suffix_bound bound ht te tl h hd eqF (en _ edge)
  have cut := st'.exterior_suffix_size orient longer maxS large bound ht te tl h hd eqF (en _ edge)
  have len : (y[i]::tail).length + i = y.length := by simp [tail]; omega
  exact ⟨by omega,by omega⟩

end Thomasse.Marked
