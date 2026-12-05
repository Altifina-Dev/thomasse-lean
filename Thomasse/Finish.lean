import Thomasse.InductiveBounds
import Thomasse.EndRegion

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

/-- Once the two marked-entrance applications have excluded common targets,
induction in the two regions and the cycle splice contradict the packing cap. -/
theorem contradiction_of_separation {d N k q x : ℕ} {U M W : Finset α}
    {A D : Finset (Finset α)} (orient : IsOriented arc) (deg : MinOut arc d)
    (maxOrder : N ≤ 2*d+1) (bound : PackingBound arc N A)
    (allowed : ∀ C, IsCycleSupport arc C → k < C.card → C ∈ A)
    (admit : D ⊆ A) (genuine : ∀ C ∈ D, IsCycleSupport arc C)
    (pair : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
    (budget : (D.biUnion id).card + x = N) (kx : k ≤ x)
    (inhabitedU : U.Nonempty) (sepU : Disjoint U (D.biUnion id))
    (sepW : Disjoint W (D.biUnion id)) (sepWU : Disjoint W U)
    (partition : ∀ v, v ∈ U ∨ v ∈ D.biUnion id ∨ v ∈ W)
    (boundary : M ⊆ D.biUnion id) (smallM : M.card ≤ d)
    (outU : ∀ u ∈ U, ∀ v, arc u v → v ∈ U ∨ v ∈ M)
    (cutU : ∀ C ⊆ U, C.Nonempty → C ≠ U →
      ∃ c ∈ C, ∃ v ∈ U, v ∉ C ∧ arc c v)
    (incoming : ∃ v ∉ U, ∃ u ∈ U, arc v u)
    (hq : 0 < q) (enough : q-1 ≤ d-M.card) (seed : ∃ v, LongEnd arc W q v)
    (outW : ∀ u, LongEnd arc W q u → ∀ v, arc u v → v ∈ W ∨ v ∈ (D.biUnion id) \ M)
    (ih : ∀ (S : Finset α), S.Nonempty → (∃ v, v ∉ S) → ∀ n,
      MinOut (fun a b : S => arc a.val b.val) n → StrictStatement (fun a b : S => arc a.val b.val) n) :
    False := by
  classical
  let E := D.biUnion id
  let a := d-M.card
  let b := d-(E \ M).card
  have total : (∑ C ∈ D, C.card) + x = N := by
    rwa [Finset.card_biUnion (t := id) (fun _ h _ h' hn => pair _ h _ h' hn)] at budget
  have inside {C} (hc : C ∈ D) : C ⊆ E := fun _ hy => Finset.mem_biUnion.mpr ⟨C,hc,hy⟩
  obtain ⟨w,t,_,_,ht,_⟩ := seed
  have wW : w ∈ W := ht _ List.mem_cons_self
  have wU : w ∉ U := Finset.disjoint_left.mp sepWU wW
  have idegU := minOut_induced_of_lower (fun u (hu : u ∈ U) => degree_inside deg (outU u hu))
  have hU := ih U inhabitedU ⟨w,wU⟩ a idegU
  have lowU := facts_from_induction hU (bound_induced_paths bound total admit pair
    (fun _ hc => sepU.mono_right (inside hc)))
  have hdiff : (E \ M).card + M.card = E.card := Finset.card_sdiff_add_card_eq_card boundary
  have nums : b ≥ a ∧ x ≤ a+b+1 ∧ b+(E \ M).card = d := by
    change (E.card+x=N) at budget
    dsimp [b,a] at *
    omega
  obtain ⟨V,hV,hVW,closed,ends,degreeV⟩ := closed_region_of_end_degree orient hq
    (enough.trans nums.1) (by exact ⟨w,t,‹(w :: t).Nodup›,‹(w :: t).IsChain _›,ht,‹_ ≤ t.length+1›⟩)
    (fun u hu => degree_inside deg (outW u hu))
  obtain ⟨u₀,hu₀⟩ := inhabitedU
  have uV : u₀ ∉ V := fun h => Finset.disjoint_left.mp sepWU (hVW h) hu₀
  have iV := ih V hV ⟨u₀,uV⟩ b (minOut_induced_of_lower degreeV)
  have lowV := facts_from_induction iV (bound_induced_paths bound total admit pair
    (fun _ hc => (sepW.mono_left hVW).mono_right (inside hc)))
  obtain ⟨eqU,eqV⟩ := exterior_degrees_equal nums.2.1 lowU.1 lowV.1
  obtain ⟨C,huC,hCU,hC,hclosedC⟩ := tournament_class_of_induced_exception (lowU.2 eqU) hu₀
  have eqC : C = U := by
    by_contra hn
    obtain ⟨c,hc,v,hv,hvC,ha⟩ := cutU C hCU ⟨u₀,huC⟩ hn
    exact hvC (hclosedC c hc v hv ha)
  subst C
  have Usize : U.card = x := hC.1.trans eqU.symm
  obtain ⟨z,hz⟩ := hV
  obtain ⟨T,hzT,hTV,hT,hclosedT⟩ := tournament_class_of_induced_exception (lowV.2 eqV) hz
  have zW := hVW hz
  have zU := Finset.disjoint_left.mp sepWU zW
  have zE : z ∉ E := Finset.disjoint_left.mp sepW zW
  have fromZ := full_exits_of_regular deg hT hzT (M := E \ M) (by
    intro y hy
    rcases outW z (ends z hz) y hy with yw | ye
    · exact Or.inl (hclosedT z hzT y (closed z hz y yw hy) hy)
    · exact Or.inr ye) nums.2.2.le
  obtain ⟨v,hvU,u,hu,edge⟩ := incoming
  have hvE : v ∈ E := by
    rcases partition v with h | h | h
    · exact (hvU h).elim
    · exact h
    obtain ⟨p,hp,mem⟩ := hC.hamilton_from orient hu
    have pU : (u::p).toFinset = U := by ext j; simpa using mem j
    have pp : IsPath arc (v::u::p) :=
      ⟨by simp,List.nodup_cons.mpr ⟨fun hv => hvU ((mem v).mp hv),hp.2.1⟩,
        .cons_cons edge hp.2.2⟩
    have pack : IsPacking arc A (v::u::p) D := by
      refine ⟨pp,admit,?_,pair⟩
      intro X hX
      apply Finset.disjoint_left.mpr
      intro y hy hxy
      rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | hm
      · exact Finset.disjoint_left.mp sepW h (inside hX hxy)
      · exact Finset.disjoint_left.mp sepU ((mem y).mp hm) (inside hX hxy)
    have bad := bound _ _ pack
    have plen : (u::p).length = x := by rw [← Usize,← pU,List.toFinset_card_of_nodup hp.2.1]
    simp only [packingOrder,List.length_cons] at bad plen
    omega
  apply final_splice orient hC bound allowed (by omega) (by omega) admit genuine pair
    (fun _ hc => (sepU.mono_right (inside hc)).symm) (fun _ hc hz' => zE (inside hc hz'))
    zU hvE hu edge
  intro s hs
  by_cases hM : s ∈ M
  · exact Or.inl (fun u hu => full_exits_of_regular deg hC hu (outU u hu)
      (by dsimp [a]; omega) _ hM)
  · exact Or.inr (fromZ _ (Finset.mem_sdiff.mpr ⟨hs,hM⟩))

end Thomasse
