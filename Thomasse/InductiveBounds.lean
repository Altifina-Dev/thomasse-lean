import Thomasse.Reduction
import Thomasse.Splice

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

/-- The packing cap bounds every path in a region disjoint from the retained cycles. -/
theorem bound_induced_paths {A D : Finset (Finset α)} {N x : ℕ} {S : Finset α}
    (bound : PackingBound arc N A) (sum : (∑ C ∈ D, C.card) + x = N)
    (adm : D ⊆ A) (pair : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
    (sep : ∀ C ∈ D, Disjoint S C) :
    ∀ p : List S, IsPath (fun u v : S => arc u.val v.val) p → p.length ≤ x := by
  intro p hp
  let l := p.map Subtype.val
  have path : IsPath arc l :=
    ⟨fun h => hp.1 (List.map_eq_nil_iff.mp h), hp.2.1.map Subtype.val_injective,
      (List.isChain_map _).mpr hp.2.2⟩
  have sub : l.toFinset ⊆ S := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact w.property
  have pack : IsPacking arc A l D := ⟨path,adm,fun C hC => (sep C hC).mono_left sub,pair⟩
  have b := bound l D pack
  simp only [packingOrder,l,List.length_map] at b
  omega

omit [DecidableEq α] in
/-- Consequences of the inductive theorem in a smaller region with bounded paths. -/
theorem facts_from_induction {s : Finset α} {d x : ℕ}
    (ih : StrictStatement (fun u v : s => arc u.val v.val) d)
    (bound : ∀ p : List s, IsPath (fun u v : s => arc u.val v.val) p → p.length ≤ x) :
    2*d+1 ≤ x ∧
      (x = 2*d+1 → Exceptional (fun u v : s => arc u.val v.val) d) := by
  rcases ih.1 with ⟨p,hp,hn⟩ | he
  · have h := bound p hp
    exact ⟨by omega, fun eq => by omega⟩
  · obtain ⟨p,hp,hn⟩ := (ih.2 he).1
    exact ⟨hn ▸ bound p hp, fun _ => he⟩

omit [DecidableEq α] in
theorem tournament_class_of_induced_exception {s : Finset α} {d : ℕ}
    (he : Exceptional (fun u v : s => arc u.val v.val) d) {u : α} (hu : u ∈ s) :
    ∃ C : Finset α, u ∈ C ∧ C ⊆ s ∧ IsRegularTournamentOn arc d C ∧
      ∀ x ∈ C, ∀ y ∈ s, arc x y → y ∈ C := by
  obtain ⟨c,hc,block⟩ := he ⟨u,hu⟩
  let emb : s ↪ α := Function.Embedding.subtype _
  refine ⟨c.map emb, Finset.mem_map.mpr ⟨⟨u,hu⟩,hc,rfl⟩, ?_,
    tournament_of_induced block.tournament, ?_⟩
  · intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
    exact w.property
  · intro x hx y hy hxy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨⟨y,hy⟩,block.2.2.2 x' hx' ⟨y,hy⟩ (Or.inl hxy),rfl⟩

/-- Counting the targets that can lie outside S leaves a lower bound inside S. -/
theorem degree_inside {S M : Finset α} {d : ℕ} {u : α}
    (deg : MinOut arc d) (cover : ∀ v, arc u v → v ∈ S ∨ v ∈ M) :
    ∃ B : Finset α, B ⊆ S ∧ d-M.card ≤ B.card ∧ ∀ v ∈ B, arc u v := by
  classical
  obtain ⟨t,ht,ha⟩ := deg u
  let B := t ∩ S
  have sub : t ⊆ B ∪ M := by
    intro v hv
    rcases cover v (ha v hv) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv,h⟩)
    · exact Finset.mem_union_right _ h
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  exact ⟨B,Finset.inter_subset_right,by omega,fun v hv => ha v (Finset.mem_inter.mp hv).1⟩

/-- At equality, all permitted exterior vertices must be targets. -/
theorem full_exits_of_regular {C M : Finset α} {d a : ℕ} {u : α}
    (deg : MinOut arc d) (regular : IsRegularTournamentOn arc a C) (hu : u ∈ C)
    (cover : ∀ v, arc u v → v ∈ C ∨ v ∈ M) (cap : a + M.card ≤ d) :
    ∀ v ∈ M, arc u v := by
  obtain ⟨I,hI,inside⟩ := regular.2.2 u hu
  obtain ⟨t,ht,out⟩ := deg u
  have sub : t ⊆ I ∪ M := by
    intro v hv
    rcases cover v (out v hv) with h | h
    · exact Finset.mem_union_left _ ((inside v).mpr ⟨h,out v hv⟩)
    · exact Finset.mem_union_right _ h
  have eq := Finset.eq_of_subset_of_card_le sub (by
    have b := Finset.card_union_le I M
    omega)
  exact fun v hv => out v (eq ▸ Finset.mem_union_right I hv)

omit [DecidableEq α] in
theorem minOut_induced_of_lower {s : Finset α} {a : ℕ}
    (lower : ∀ u ∈ s, ∃ B : Finset α, B ⊆ s ∧ a ≤ B.card ∧ ∀ v ∈ B, arc u v) :
    MinOut (fun u v : s => arc u.val v.val) a := by
  apply minOut_induced
  intro u hu
  obtain ⟨B,hB,hcard,edge⟩ := lower u hu
  obtain ⟨T,hTB,hT⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨T,hTB.trans hB,hT,fun v hv => edge v (hTB hv)⟩

end Thomasse
