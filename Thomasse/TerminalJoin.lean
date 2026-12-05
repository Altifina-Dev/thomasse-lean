import Thomasse.Rotations
import Thomasse.MarkedDefinitions
import Thomasse.Splice

namespace Thomasse.Rotation

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

/-- Attach the fixed exterior prefix to a reached packing path. The two bounds
on ends returning to the prefix are stated at actual indices of that prefix. -/
theorem terminal_from_join {R Q F : Finset α} {p y : List α} {k z : ℕ} {s v : α}
    (yp : IsPath arc y) (pp : IsPath arc p) (apart : Disjoint y.toFinset p.toFinset)
    (link : arc (y.getLast yp.1) (p.head pp.1)) (start : p.head pp.1 = s)
    (finish : p.getLast pp.1 = v) (headQ : s ∈ Q) (inside : p.toFinset ⊆ F)
    (next : ∀ i (hi : i+1 < p.length), p[i] ∈ R → p[i+1] ∈ Q)
    (onF : ∀ w ∈ F, arc v w → w ∉ Q → w ∈ p)
    (offF : ∀ w, arc v w → w ∉ F → w ∈ y)
    (onP : ∀ i (hi : i < p.length), arc v p[i] → p[i] ∉ Q → p.length ≤ i+k)
    (onY : ∀ i (hi : i < y.length), arc v y[i] →
      y.length + p.length ≤ i+k ∧ y.length ≤ i+z) :
    Nonempty (TerminalPath arc F R Q k z v) := by
  have pos := List.length_pos_iff.mpr pp.1
  have path := yp.join pp apart link
  refine ⟨⟨y++p,path,?_,y.length,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [List.getLast_append_of_ne_nil _ pp.1] using finish
  · simp; omega
  · rw [List.getElem_append_right (le_refl _)]
    simpa [← start,List.head_eq_getElem] using headQ
  · intro i hi hy
    rw [List.getElem_append_right hy]
    exact inside (List.mem_toFinset.mpr (List.getElem_mem ..))
  · intro i hi hy hR
    rw [List.getElem_append_right hy] at hR
    rw [List.getElem_append_right (by omega : y.length ≤ i+1)]
    have lim : i-y.length+1 < p.length := by simp only [List.length_append] at hi; omega
    have h := next (i-y.length) lim hR
    simpa only [Nat.sub_add_comm hy] using h
  · intro w edge hq
    by_cases hf : w ∈ F
    · exact List.mem_append_right _ (onF w hf edge hq)
    · exact List.mem_append_left _ (offF w edge hf)
  · intro i hi edge hq
    by_cases hy : i < y.length
    · rw [List.getElem_append_left hy] at edge
      simpa only [List.length_append] using (onY i hy edge).1
    · have ge := Nat.le_of_not_gt hy
      rw [List.getElem_append_right ge] at edge hq
      simp only [List.length_append] at hi ⊢
      have bound := onP (i-y.length) (by omega) edge hq
      omega
  · intro i _ hy edge _
    rw [List.getElem_append_left hy] at edge
    exact (onY i hy edge).2

end Thomasse.Rotation
