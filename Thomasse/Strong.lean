import Thomasse.Reduction

namespace Thomasse

universe u
variable {α : Type u} {arc : α → α → Prop} {d : ℕ}

/-- Cut characterization of strong connectivity in a finite digraph. -/
def StrongCuts [Fintype α] (arc : α → α → Prop) : Prop :=
  ∀ s : Finset α, s.Nonempty → s ≠ Finset.univ →
    ∃ u ∈ s, ∃ v ∉ s, arc u v

theorem StrongCuts.reachable [Fintype α] (h : StrongCuts arc) (a b : α) :
    Relation.ReflTransGen arc a b := by
  classical
  let s := Finset.univ.filter (Relation.ReflTransGen arc a)
  have mem (v) : v ∈ s ↔ Relation.ReflTransGen arc a v := by simp [s]
  by_contra hno
  have proper : s ≠ Finset.univ := fun e => hno ((mem b).mp (e ▸ Finset.mem_univ b))
  obtain ⟨u, hu, v, hv, huv⟩ := h s ⟨a, (mem a).mpr .refl⟩ proper
  exact hv ((mem v).mpr (((mem u).mp hu).tail huv))

/-- Induction on host order applies at every degree on a nonempty proper induced set. -/
def ProperInduction [Fintype α] (arc : α → α → Prop) : Prop :=
  ∀ s : Finset α, s.Nonempty → s.card < Fintype.card α →
    ∀ a, MinOut (fun u v : s => arc u.val v.val) a →
      StrictStatement (fun u v : s => arc u.val v.val) a

/-- The finite hypotheses available after minimizing host order over all degrees. -/
structure FiniteStrongCounterexample [Fintype α] (arc : α → α → Prop) (d : ℕ) : Prop where
  oriented : IsOriented arc
  degree : MinOut arc d
  positive : 0 < d
  noPath : ¬ HasPath arc (2*d+1)
  nonexceptional : ¬ Exceptional arc d
  strong : StrongCuts arc
  order : 2*d+2 ≤ Fintype.card α
  properInduction : ProperInduction arc

theorem exceptional_zero_of_no_arc (ho : IsOriented arc) (hno : ¬ HasPath arc 1) :
    Exceptional arc 0 := by
  classical
  have absent (u v) : ¬ arc u v := by
    intro huv
    have hne : u ≠ v := by
      rintro rfl
      exact ho huv huv
    exact hno ⟨[u, v], ⟨by simp, by simp [hne], .cons_cons huv (.singleton _)⟩, rfl⟩
  intro u
  refine ⟨{u}, by simp, by simp, ?_, ?_, ?_⟩
  · simp
  · intro v _
    exact ⟨∅, rfl, by simp [absent]⟩
  · intro v _ w h
    exact (h.elim (absent v w) (absent w v)).elim

private theorem blocks_of_closed [Fintype α] (ho : IsOriented arc) (deg : MinOut arc d)
    (hno : ¬ HasPath arc (2*d+1)) (ih : ProperInduction arc)
    {s : Finset α} (hn : s.Nonempty) (hsmall : s.card < Fintype.card α)
    (closed : ∀ u ∈ s, ∀ v, arc u v → v ∈ s) :
    ∀ u ∈ s, ∃ c : Finset α, c ⊆ s ∧ u ∈ c ∧ IsRegularBlock arc d c := by
  have deg' : MinOut (fun u v : s => arc u.val v.val) d := by
    apply minOut_induced
    intro u hu
    obtain ⟨t, ht, hed⟩ := deg u
    exact ⟨t, fun v hv => closed u hu v (hed v hv), ht, hed⟩
  rcases (ih s hn hsmall d deg').1 with hp | he
  · exact (hno hp.of_induced).elim
  intro u hu
  obtain ⟨c, hc, block⟩ := he ⟨u, hu⟩
  let emb : s ↪ α := Function.Embedding.subtype _
  refine ⟨c.map emb, ?_, Finset.mem_map.mpr ⟨⟨u, hu⟩, hc, rfl⟩,
    (tournament_of_induced block.tournament).isolated_of_no_path ho hno⟩
  rintro v hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
  exact x.property

private theorem strong_of_minimal [Fintype α] (ho : IsOriented arc) (deg : MinOut arc d)
    (hno : ¬ HasPath arc (2*d+1)) (hnex : ¬ Exceptional arc d) (ih : ProperInduction arc) :
    StrongCuts arc := by
  classical
  intro s hn proper
  by_contra! closed
  have hsmall : s.card < Fintype.card α := by
    simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ s) proper)
  have blocks := blocks_of_closed ho deg hno ih hn hsmall
    (fun u hu v huv => by by_contra hv; exact closed u hu v hv huv)
  have hcompl : sᶜ.Nonempty := by
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < Finset.univ.card by simpa using hsmall)
    exact ⟨v, Finset.mem_compl.mpr hv⟩
  have blocks' := blocks_of_closed ho deg hno ih hcompl
    ((Finset.card_compl_lt_iff_nonempty s).mpr hn) (by
      intro u hu v huv
      apply Finset.mem_compl.mpr
      intro hv
      obtain ⟨c, hcs, hvc, hb⟩ := blocks v hv
      exact Finset.mem_compl.mp hu (hcs (hb.2.2.2 v hvc u (.inr huv))))
  apply hnex
  intro u
  by_cases hu : u ∈ s
  · obtain ⟨c, _, hc, hb⟩ := blocks u hu
    exact ⟨c, hc, hb⟩
  · obtain ⟨c, _, hc, hb⟩ := blocks' u (Finset.mem_compl.mpr hu)
    exact ⟨c, hc, hb⟩

private theorem order_of_nonexceptional [Fintype α] [Nonempty α]
    (ho : IsOriented arc) (deg : MinOut arc d)
    (hno : ¬ HasPath arc (2*d+1)) (hnex : ¬ Exceptional arc d) :
    2*d+2 ≤ Fintype.card α := by
  classical
  by_contra! small
  have deg' (v : α) (_ : v ∈ (Finset.univ : Finset α)) :
      d ≤ (Finset.univ.filter (arc v)).card := by
    obtain ⟨t, ht, hed⟩ := deg v
    rw [← ht]
    exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hed x hx⟩
  have reg := regular_of_order_le ho Finset.univ_nonempty deg'
    (show (Finset.univ : Finset α).card ≤ 2*d+1 by simpa using (show Fintype.card α ≤ 2*d+1 by omega))
  exact hnex (fun v => ⟨Finset.univ, Finset.mem_univ v, reg.isolated_of_no_path ho hno⟩)

/-- From a contradiction under the minimal finite strong hypotheses, recover the
strict statement at all degrees, including zero, on arbitrary nonempty hosts. -/
theorem strict_of_minimal_strong
    (refute : ∀ (β : Type u) [Fintype β] [Nonempty β] (r : β → β → Prop) (a : ℕ),
      FiniteStrongCounterexample r a → False)
    [Nonempty α] (ho : IsOriented arc) (deg : MinOut arc d) : StrictStatement arc d := by
  classical
  have finite_case (n : ℕ) : ∀ (β : Type u) [Fintype β] [Nonempty β],
      Fintype.card β = n → ∀ (r : β → β → Prop) (a : ℕ),
      IsOriented r → MinOut r a → StrictStatement r a := by
    induction n using Nat.strong_induction_on with
    | h n rec =>
      intro β _ _ hsize r a hr hd
      refine ⟨?_, fun he => Exceptional.sharp hr he⟩
      by_cases hp : HasPath r (2*a+1)
      · exact Or.inl hp
      right
      by_contra he
      have ha : 0 < a := by
        by_contra! hz
        have hzero : a = 0 := by omega
        subst a
        exact he (exceptional_zero_of_no_arc hr hp)
      have ih : ProperInduction r := by
        intro s hn hs b hb
        let : Nonempty s := ⟨⟨hn.choose, hn.choose_spec⟩⟩
        exact rec s.card (hsize ▸ hs) s (Fintype.card_coe _) _ b
          (fun _ _ h => hr h) hb
      exact refute β r a ⟨hr, hd, ha, hp, he, strong_of_minimal hr hd hp he ih,
        order_of_nonexceptional hr hd hp he, ih⟩
  apply strict_of_finite ho deg
  intro s hn hd
  let : Nonempty s := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  exact (finite_case _ s rfl _ d (fun _ _ h => ho h) hd).1

end Thomasse
