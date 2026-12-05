import Thomasse.Admission
import Thomasse.Tournament

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

/-- Join two disjoint graph paths using an arc from the last vertex to the first. -/
theorem IsPath.join {p t : List α} (hp : IsPath arc p) (ht : IsPath arc t)
    (dis : Disjoint p.toFinset t.toFinset) (link : arc (p.getLast hp.1) (t.head ht.1)) :
    IsPath arc (p ++ t) := by
  refine ⟨by simp [hp.1], List.nodup_append.mpr ⟨hp.2.1,ht.2.1,?_⟩, ?_⟩
  · intro a ha b hb h
    subst b
    exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  · apply hp.2.2.append ht.2.2
    simpa [List.getLast?_eq_some_getLast hp.1, List.head?_eq_some_head ht.1] using link

/-- Splice a spanning path of the first exterior region into the cycle with an
arc entering it. The other region supplies either a singleton or the first vertex. -/
theorem final_splice {A D : Finset (Finset α)} {U : Finset α} {K N a : ℕ}
    (orient : IsOriented arc) (reg : IsRegularTournamentOn arc a U)
    (bound : PackingBound arc N A)
    (longer : ∀ C, IsCycleSupport arc C → K < C.card → C ∈ A)
    (small : K ≤ U.card) (total : (∑ c ∈ D, c.card) + U.card = N)
    (admit : D ⊆ A) (gen : ∀ C ∈ D, IsCycleSupport arc C)
    (pair : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
    (off : ∀ C ∈ D, Disjoint C U)
    {z v u : α} (hzE : ∀ C ∈ D, z ∉ C) (hzU : z ∉ U)
    (hv : v ∈ D.biUnion id) (hu : u ∈ U) (incoming : arc v u)
    (split : ∀ s ∈ D.biUnion id, (∀ t ∈ U, arc t s) ∨ arc z s) : False := by
  classical
  obtain ⟨C,hC,hvC⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨p,hp,hvlast,hpC,_⟩ := (gen C hC).end_at hvC
  obtain ⟨t,ht,hmem⟩ := reg.hamilton_from orient hu
  let H := u :: t
  have hHU : H.toFinset = U := by ext y; simpa [H] using hmem y
  have hv' : p.getLast hp.1 = v := by
    simpa only [List.getLast?_eq_some_getLast hp.1, Option.some.injEq] using hvlast
  have enter : arc (p.getLast hp.1) (H.head ht.1) := by simpa [H,hv'] using incoming
  have joined : IsPath arc (p ++ H) :=
    hp.join ht (by rw [hpC,hHU]; exact off C hC) enter
  let enlarged := C ∪ U
  have support : (p ++ H).toFinset = enlarged := by simp [enlarged,hpC,hHU]
  have span : (p ++ H).length = enlarged.card := by
    rw [← support, List.toFinset_card_of_nodup joined.2.1]
  have size : enlarged.card = C.card + U.card := Finset.card_union_of_disjoint (off C hC)
  have bigger : K < enlarged.card := by have bel := (gen C hC).1; omega
  have rest {X} (hX : X ∈ D.erase C) : Disjoint enlarged X := by
    obtain ⟨hne,hXD⟩ := Finset.mem_erase.mp hX
    exact Finset.disjoint_union_left.mpr ⟨pair C hC X hXD hne.symm,(off X hXD).symm⟩
  have fresh : enlarged ∉ D.erase C := by
    intro h
    have hc : u ∈ enlarged := Finset.mem_union_right _ hu
    exact Finset.disjoint_left.mp (rest h) hc hc
  have zoff : z ∉ enlarged := fun h => (Finset.mem_union.mp h).elim (hzE C hC) hzU
  have oth {X} (hX : X ∈ D.erase C) := (Finset.mem_erase.mp hX).2
  have sum := D.sum_erase_add Finset.card hC
  let s := p.head hp.1
  have smem : s ∈ C := hpC ▸ List.mem_toFinset.mpr (List.head_mem hp.1)
  have smemE : s ∈ D.biUnion id := Finset.mem_biUnion.mpr ⟨C,hC,smem⟩
  rcases split s smemE with all | fromZ
  · have lastmem : H.getLast ht.1 ∈ U := hHU ▸ List.mem_toFinset.mpr (List.getLast_mem ht.1)
    have cycle : IsCycleSupport arc enlarged := by
      refine ⟨by have h := (gen C hC).1; omega, p++H, joined, support, ?_⟩
      simpa [s,List.getLast_append_of_ne_nil _ ht.1, List.head_append_of_ne_nil hp.1] using
        all _ lastmem
    let D' := insert enlarged (D.erase C)
    have pack : IsPacking arc A [z] D' := by
      refine ⟨⟨by simp,by simp,by simp⟩, ?_, ?_, ?_⟩
      · intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX
        · exact longer _ cycle bigger
        · exact admit (oth hX)
      · intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX
        · simpa using zoff
        · simpa using hzE X (oth hX)
      · intro X hX Y hY hne
        rcases Finset.mem_insert.mp hX with rfl | hX <;>
          rcases Finset.mem_insert.mp hY with rfl | hY
        · exact (hne rfl).elim
        · exact rest hY
        · exact (rest hX).symm
        · exact pair _ (oth hX) _ (oth hY) hne
    have b := bound [z] D' pack
    simp only [packingOrder,D',Finset.sum_insert fresh,List.length_singleton] at b
    omega
  · have zp : IsPath arc [z] := ⟨by simp, by simp, by simp⟩
    have full : IsPath arc ([z] ++ (p++H)) := zp.join joined
      (by simpa [support] using zoff) (by simpa [s,List.head_append_of_ne_nil hp.1] using fromZ)
    have alloff : ∀ X ∈ D.erase C, Disjoint ([z] ++ (p++H)).toFinset X := by
      intro X hX
      rw [List.toFinset_append,support,Finset.disjoint_union_left]
      exact ⟨by simpa using hzE X (oth hX), rest hX⟩
    have pack : IsPacking arc A ([z] ++ (p++H)) (D.erase C) :=
      ⟨full,fun _ hX => admit (oth hX),alloff,fun _ hX _ hY => pair _ (oth hX) _ (oth hY)⟩
    have b := bound _ _ pack
    simp only [packingOrder, List.length_append, List.length_singleton] at b span
    omega

end Thomasse
