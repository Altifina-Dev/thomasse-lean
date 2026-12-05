import Thomasse.Admission

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

/-- Closing a nonempty simple path in an oriented graph requires three vertices. -/
theorem cycleSupport_of_closing {p : List α} (oriented : IsOriented arc) (hp : IsPath arc p)
    (close : arc (p.getLast hp.1) (p.head hp.1)) : IsCycleSupport arc p.toFinset := by
  refine ⟨?_, p, hp, rfl, close⟩
  rw [List.toFinset_card_of_nodup hp.2.1]
  cases p with
  | nil => exact (hp.1 rfl).elim
  | cons u tail =>
    cases tail with
    | nil => exact (oriented close close).elim
    | cons v rest =>
      cases rest with
      | nil => exact (oriented (List.isChain_cons_cons.mp hp.2.2).1 close).elim
      | cons w tail => simp

/-- A target other than the start leaves a nonempty prefix. If its suffix is
longer than the cutoff, the return arc closes a genuine cycle above the cutoff. -/
theorem long_suffix_split {p : List α} {k : ℕ} (hp : IsPath arc p)
    (i : ℕ) (hi : i < p.length) (differ : p[i] ≠ p.head hp.1)
    (closing : arc (p.getLast hp.1) p[i]) (long : k < p.length-i)
    (_hk : 1 ≤ k) (ho : IsOriented arc) :
    ∃ (a c : List α) (_ha : a ≠ []) (hc : c ≠ []),
      p = a ++ c ∧ c.head hc = p[i] ∧ IsCycleSupport arc c.toFinset ∧ k < c.toFinset.card := by
  have split := List.take_append_drop i p
  have hne : p.drop i ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_drop]
    omega
  have nz : 0 < i := by
    cases i with
    | zero => exact (differ (List.getElem_zero hi)).elim
    | succ => omega
  have ane : p.take i ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_take]
    omega
  have hs : IsPath arc (p.take i ++ p.drop i) := by rwa [split]
  have suffix : IsPath arc (p.drop i) :=
    ⟨hne, (List.nodup_append.mp hs.2.1).2.1, hs.2.2.right_of_append⟩
  have start : (p.drop i).head hne = p[i] := List.head_drop hne
  have en : (p.drop i).getLast hne = p.getLast hp.1 := List.getLast_drop hne
  refine ⟨_, _, ane, hne, split.symm, start, cycleSupport_of_closing ho suffix ?_, ?_⟩
  · rwa [start, en]
  · rwa [List.toFinset_card_of_nodup suffix.2.1, List.length_drop]

end Thomasse
