import Thomasse.Basic
import Mathlib.Data.Finset.Union

namespace Thomasse

variable {α : Type*} {arc : α → α → Prop}

theorem hasPath_of_order_le {p : List α} (hp : IsPath arc p) {m : ℕ}
    (hm : m + 1 ≤ p.length) : HasPath arc m := by
  have hlen : (p.take (m+1)).length = m+1 := by simp [List.length_take, Nat.min_eq_left hm]
  refine ⟨_, ⟨?_, (List.take_sublist ..).nodup hp.2.1, hp.2.2.take _⟩, hlen⟩
  intro h
  simp [h] at hlen

/-- A simple path in the finitely branching selection, stored last vertex first. -/
private inductive Trace (out : α → Finset α) (root : α) : List α → Prop
  | start : Trace out root [root]
  | step {v w : α} {tail : List α} : Trace out root (v :: tail) →
      w ∈ out v → w ∉ v :: tail → Trace out root (w :: v :: tail)

private theorem Trace.path {out : α → Finset α} {root : α} {l : List α}
    (valid : ∀ u, ∀ v ∈ out u, arc u v) (h : Trace out root l) : IsPath arc l.reverse := by
  induction h with
  | start => exact ⟨by simp, by simp, by simp⟩
  | @step v w t _ hedge hfresh ih =>
    refine ⟨by simp, List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨hfresh, ?_⟩), ?_⟩
    · exact List.nodup_reverse.mp ih.2.1
    · apply List.isChain_reverse.mpr
      exact List.IsChain.cons_cons (valid _ _ hedge) (List.isChain_reverse.mp ih.2.2)

private theorem Trace.ends {out : α → Finset α} {root : α} {l : List α}
    (h : Trace out root l) {z : α} (hz : z ∈ l) : ∃ t, Trace out root (z :: t) := by
  induction h with
  | start =>
    have hz' : z = root := by simpa using hz
    subst z
    exact ⟨[], .start⟩
  | @step v w t h he hf ih =>
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact ⟨_, .step h he hf⟩
    · exact ih hmem

private noncomputable def ball (out : α → Finset α) (root : α) : ℕ → Finset α := by
  classical
  exact Nat.rec {root} (fun _ s => s ∪ s.biUnion out)

private theorem ball_mono (out : α → Finset α) (root : α) {i j : ℕ} (h : i ≤ j) :
    ball out root i ⊆ ball out root j := by
  classical
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (Finset.subset_union_left)

private theorem Trace.inBall {out : α → Finset α} {root : α} {l : List α} (h : Trace out root l) :
    ∀ v t, l = v :: t → v ∈ ball out root t.length := by
  classical
  induction h with
  | start => rintro _ _ ⟨⟩; simp [ball]
  | @step v w t _ he _ ih =>
    rintro _ _ ⟨⟩
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨v, ih v t rfl, he⟩

/-- Under path absence, every starting vertex belongs to a finite induced subgraph
still having at least d outneighbors at each vertex. The host may be infinite. -/
theorem finiteCore {d m : ℕ} (degree : MinOut arc d) (absent : ¬ HasPath arc m) (root : α) :
    ∃ s : Finset α, root ∈ s ∧
      ∀ u ∈ s, ∃ t : Finset α, t ⊆ s ∧ t.card = d ∧ ∀ v ∈ t, arc u v := by
  classical
  choose out hcard valid using degree
  let s := (ball out root m).filter fun v => ∃ t, Trace out root (v :: t)
  have inside {v : α} {t : List α} (h : Trace out root (v :: t)) : v ∈ s := by
    apply Finset.mem_filter.mpr
    have p := h.path valid
    have bound : t.length ≤ m := by
      by_contra! bad
      apply absent
      apply hasPath_of_order_le p
      simp only [List.length_reverse, List.length_cons]
      omega
    exact ⟨ball_mono out root bound (h.inBall v t rfl), _, h⟩
  refine ⟨s, inside (.start : Trace out root [root]), ?_⟩
  intro u hu
  obtain ⟨t, h⟩ := (Finset.mem_filter.mp hu).2
  refine ⟨out u, ?_, hcard u, valid u⟩
  intro v hv
  by_cases old : v ∈ u :: t
  · obtain ⟨t', h'⟩ := h.ends old
    exact inside h'
  · exact inside (h.step hv old)

end Thomasse
