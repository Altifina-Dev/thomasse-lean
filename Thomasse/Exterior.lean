import Thomasse.FiniteCore
import Thomasse.Admission

namespace Thomasse

variable {α : Type*} {arc : α → α → Prop}

/-- The tail is stored in reverse order, so its head is the prescribed path end. -/
def LongEnd (arc : α → α → Prop) (W : Finset α) (q : ℕ) (v : α) : Prop :=
  ∃ t : List α, (v :: t).Nodup ∧ (v :: t).IsChain (fun u w => arc w u) ∧
    (∀ z ∈ v :: t, z ∈ W) ∧ q ≤ t.length + 1

theorem LongEnd.truncate {W : Finset α} {q : ℕ} {v : α} (hq : 0 < q)
    (h : LongEnd arc W q v) :
    ∃ t : List α, IsPath arc (t ++ [v]) ∧ (∀ z ∈ t ++ [v], z ∈ W) ∧ t.length + 1 = q := by
  obtain ⟨u, hn, hh, hm, hl⟩ := h
  let a := u.take (q-1)
  have hsub : (v :: a).Sublist (v :: u) := (List.take_sublist ..).cons_cons v
  have hpre : (v :: a) <+: (v :: u) :=
    ⟨u.drop (q-1), by simp [a]⟩
  have hp : IsPath arc (v :: a).reverse :=
    ⟨by simp, List.nodup_reverse.mpr (hsub.nodup hn), List.isChain_reverse.mpr (hh.prefix hpre)⟩
  refine ⟨a.reverse, by simpa only [List.reverse_cons] using hp, ?_, ?_⟩
  · intro z hz
    apply hm z
    apply hsub.subset
    simpa [List.mem_cons, or_comm] using hz
  · simp only [List.length_reverse, a, List.length_take]
    omega

/-- Simple connectors starting at C with all later vertices outside C. -/
private inductive ExitTrace (arc : α → α → Prop) (W C : Finset α) : List α → Prop
  | start {v : α} : v ∈ C → ExitTrace arc W C [v]
  | step {v w : α} {tail : List α} : ExitTrace arc W C (v::tail) → arc v w →
      w ∈ W → w ∉ C → w ∉ v::tail → ExitTrace arc W C (w::v::tail)

private theorem ExitTrace.mem_end {W C : Finset α} {l : List α}
    (h : ExitTrace arc W C l) {z : α} (hm : z ∈ l) : ∃ t, ExitTrace arc W C (z::t) := by
  induction h with
  | @start v hv =>
    have h' : z = v := by simpa using hm
    subst z
    exact ⟨[], .start hv⟩
  | @step v w t h ha hw hc hf ih =>
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact ⟨_, .step h ha hw hc hf⟩
    · exact ih hmem

private theorem ExitTrace.extendPath {W C : Finset α} {q : ℕ}
    (hcw : C ⊆ W) (base : ∀ v ∈ C, LongEnd arc C q v) {l : List α}
    (h : ExitTrace arc W C l) :
    ∀ v t, l = v :: t → ∃ p : List α, (v :: p).Nodup ∧
      (v :: p).IsChain (fun u w => arc w u) ∧ (∀ z ∈ v :: p, z ∈ C ∨ z ∈ l) ∧
      (∀ z ∈ v :: p, z ∈ W) ∧ q ≤ p.length + 1 := by
  induction h with
  | @start v hv =>
    rintro _ _ ⟨⟩
    obtain ⟨p, hn, hc, hm, hl⟩ := base v hv
    exact ⟨p, hn, hc, fun z hz => Or.inl (hm z hz), fun z hz => hcw (hm z hz), hl⟩
  | @step v w t _ ha hw hc hf ih =>
    rintro _ _ ⟨⟩
    obtain ⟨p, hn, hch, hm, hmW, hl⟩ := ih v t rfl
    refine ⟨v::p, List.nodup_cons.mpr ⟨fun h => (hm w h).elim hc hf, hn⟩,
      .cons_cons ha hch, ?_, ?_, by simp; omega⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr List.mem_cons_self
      · exact (hm z hz).imp_right (List.mem_cons_of_mem _)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hw
      · exact hmW z hz

/-- A path inside the closure can end at any reached vertex while keeping the
original lower bound on its order. A return to the old connector uses its prefix. -/
theorem closed_region_of_long_ends {W C : Finset α} {q : ℕ}
    (hc : C.Nonempty) (hcw : C ⊆ W) (base : ∀ v ∈ C, LongEnd arc C q v) :
    ∃ V : Finset α, V.Nonempty ∧ V ⊆ W ∧ (∀ u ∈ V, ∀ v ∈ W, arc u v → v ∈ V) ∧
      ∀ v ∈ V, LongEnd arc W q v := by
  classical
  let V := W.filter fun z => ∃ t, ExitTrace arc W C (z :: t)
  have seed {u : α} (hu : u ∈ C) : u ∈ V :=
    Finset.mem_filter.mpr ⟨hcw hu, [], .start hu⟩
  obtain ⟨u, hu⟩ := hc
  refine ⟨V, ⟨u, seed hu⟩, Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha z hz edge
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp ha).2
    by_cases hC : z ∈ C
    · exact seed hC
    apply Finset.mem_filter.mpr
    refine ⟨hz, ?_⟩
    by_cases hm : z ∈ a :: t
    · exact ht.mem_end hm
    · exact ⟨_, ht.step edge hz hC hm⟩
  · intro v hv
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨p, hn, hch, _, hm, hlen⟩ := ht.extendPath hcw base v t rfl
    exact ⟨p, hn, hch, hm, hlen⟩

/-- Least forward-closed subset of W containing C. Every reached vertex ends a
path of order at least q entirely inside that subset. -/
theorem least_region_of_long_ends {W C : Finset α} {q : ℕ}
    (hcw : C ⊆ W) (base : ∀ v ∈ C, LongEnd arc C q v) :
    ∃ V : Finset α, C ⊆ V ∧ V ⊆ W ∧ (∀ u ∈ V, ∀ v ∈ W, arc u v → v ∈ V) ∧
      (∀ v ∈ V, LongEnd arc V q v) ∧
      ∀ R ⊆ W, C ⊆ R → (∀ u ∈ R, ∀ v ∈ W, arc u v → v ∈ R) → V ⊆ R := by
  classical
  let V := W.filter fun z => ∃ t, ExitTrace arc W C (z::t)
  have seed : C ⊆ V := fun v hv => Finset.mem_filter.mpr ⟨hcw hv,[],.start hv⟩
  refine ⟨V,seed,Finset.filter_subset _ _,?_,?_,?_⟩
  · intro a ha z hz edge
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp ha).2
    by_cases hC : z ∈ C
    · exact seed hC
    apply Finset.mem_filter.mpr
    refine ⟨hz,?_⟩
    by_cases hm : z ∈ a::t
    · exact ht.mem_end hm
    · exact ⟨_,ht.step edge hz hC hm⟩
  · intro v hv
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨p,hn,hch,hm,hw,hlen⟩ := ht.extendPath hcw base v t rfl
    refine ⟨p,hn,hch,?_,hlen⟩
    intro z hz
    rcases hm z hz with h | h
    · exact seed h
    · exact Finset.mem_filter.mpr ⟨hw z hz,ht.mem_end h⟩
  · intro R _ hC closed z hz
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hz).2
    have all {l : List α} (h : ExitTrace arc W C l) : ∀ w ∈ l, w ∈ R := by
      induction h with
      | start h => simpa using hC h
      | @step u v tail _ edge hv _ _ ih =>
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact closed u (ih _ List.mem_cons_self) _ hv edge
        · exact ih w hw
    exact all ht z List.mem_cons_self

/-- The two induction bounds on the order of a path force both equality cases. -/
theorem exterior_degrees_equal {a b x : ℕ}
    (sum : x ≤ a+b+1) (left : 2*a+1 ≤ x) (right : 2*b+1 ≤ x) :
    x = 2*a+1 ∧ x = 2*b+1 := by omega

end Thomasse
