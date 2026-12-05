import Thomasse.FirstExterior
import Thomasse.NoEntrance
import Thomasse.SecondExterior
import Thomasse.Strong

namespace Thomasse

private theorem refute_minimal {α : Type*} [Fintype α] [Nonempty α] {arc : α → α → Prop}
    {d : ℕ} (fail : FiniteStrongCounterexample arc d) : False := by
  classical
  have cap : ∀ p, IsPath arc p → p.length ≤ 2*d+1 := by
    intro p hp
    by_contra! h
    exact fail.noPath (hasPath_of_order_le hp (by omega))
  obtain ⟨p,hp,longest⟩ := exists_longestPath_of_bound (2*d+1) cap
  have outside : ∃ v : α, v ∉ p := by
    by_contra! all
    have eq : p.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun u =>
      List.mem_toFinset.mpr (all u))
    have len := List.toFinset_card_of_nodup hp.2.1
    rw [eq,Finset.card_univ] at len
    have h₁ := cap p hp
    have h₂ := fail.order
    omega
  obtain ⟨v,hv⟩ := outside
  obtain ⟨K,L,crit⟩ := exists_criticalAdmission p hp longest v hv
  have hk : 1 ≤ K.card := by
    rcases crit.critical with cyc | h
    · have h := cyc.1
      omega
    · simp [h]
  have obs : Marked.Obstruction arc L p.length K.card :=
    Marked.no_marked_entrance fail.oriented fail.degree (cap p hp) hk crit.bound crit.genuine crit.longer
  obtain ⟨r⟩ := first_exterior fail.oriented fail.degree (cap p hp) crit obs
  have comp : r.Uᶜ.Nonempty := by
    let w := r.y.head r.pack.path.1
    have hy : w ∈ r.y := List.head_mem r.pack.path.1
    exact ⟨w,Finset.mem_compl.mpr (Finset.disjoint_left.mp r.offU.1 (List.mem_toFinset.mpr hy))⟩
  have proper : r.Uᶜ ≠ Finset.univ := by
    obtain ⟨u,hu⟩ := r.nonempty
    exact fun h => (Finset.mem_compl.mp (h ▸ Finset.mem_univ u)) hu
  obtain ⟨w,hw,u,hu,edge⟩ := fail.strong _ comp proper
  apply contradiction_of_first_region fail.oriented fail.degree (cap p hp) crit.bound
    crit.longer crit.genuine obs r ⟨w,Finset.mem_compl.mp hw,u,by simpa using hu,edge⟩
  intro S hn missing n hm
  obtain ⟨w,hw⟩ := missing
  have properS : S ≠ Finset.univ := fun h => hw (h ▸ Finset.mem_univ w)
  have ssmall := Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ S) properS)
  exact fail.properInduction S hn (by simpa using ssmall) n hm

/-- Strict Thomassé with exact equality classification, for arbitrary nonempty oriented hosts. -/
theorem strict_thomasse {α : Type*} [Nonempty α] (arc : α → α → Prop) (d : ℕ)
    (ho : IsOriented arc) (degree : MinOut arc d) :
    (HasPath arc (2*d+1) ∨ Exceptional arc d) ∧
      (Exceptional arc d → HasPath arc (2*d) ∧ ∀ n, HasPath arc n → n ≤ 2*d) :=
  strict_of_minimal_strong (fun _ _ _ _ _ h => refute_minimal h) ho degree

/-- Thomassé's original bound, in edges. -/
theorem thomasse {α : Type*} [Nonempty α] (arc : α → α → Prop) (d : ℕ)
    (ho : IsOriented arc) (degree : MinOut arc d) : HasPath arc (2*d) := by
  obtain ⟨longOrExceptional,sharp⟩ := strict_thomasse arc d ho degree
  rcases longOrExceptional with ⟨p,hp,hlen⟩ | he
  · exact hasPath_of_order_le hp (by omega)
  · exact (sharp he).1

end Thomasse
