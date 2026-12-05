import Thomasse.Marked
import Thomasse.Rotations

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}
variable {L D : Finset (Finset α)} {K : Finset α} {outside : α} {N : ℕ}

theorem CriticalAdmission.nonempty (h : CriticalAdmission arc N outside K L) : K.Nonempty := by
  rcases h.critical with c | rfl
  · exact Finset.card_pos.mp (by have := c.1; omega)
  · simp

theorem CriticalAdmission.traversal (h : CriticalAdmission arc N outside K L) {u : α} (hu : u ∈ K) :
    ∃ p, IsPath arc p ∧ p.head? = some u ∧ p.length = K.card ∧ p.toFinset = K := by
  obtain ⟨p,hp,hh,hs⟩ := h.open_at hu
  exact ⟨p,hp,by simpa [List.head?_eq_some_head hp.1] using hh,
    by rw [← hs,List.toFinset_card_of_nodup hp.2.1],hs⟩

private theorem first_target {T : Finset α} (hn : T.Nonempty) {y : List α}
    (sub : ∀ v ∈ T, v ∈ y) :
    ∃ a v b, y = a ++ v :: b ∧ v ∈ T ∧ ∀ w ∈ T, w ∈ v :: b := by
  induction y with
  | nil =>
    obtain ⟨v,hv⟩ := hn
    exact (List.not_mem_nil (sub v hv)).elim
  | cons z y ih =>
    by_cases hz : z ∈ T
    · exact ⟨[],z,y,rfl,hz,sub⟩
    · obtain ⟨a,v,b,h,hv,ht⟩ := ih (fun w hw =>
        (List.mem_cons.mp (sub w hw)).resolve_left (fun e => hz (e ▸ hw)))
      exact ⟨z::a,v,b,by simp [h],hv,ht⟩

/-- At the end of the maximum off-critical witness, fewer than k outneighbors
lie on the witness path itself. Its earliest target would close a longer cycle. -/
theorem witness_internal_targets {y : List α} (ho : IsOriented arc)
    (crit : CriticalAdmission arc N outside K L) (pack : IsPacking arc L y D)
    (off : PackingOff K y D) (large : N-K.card < packingOrder y D)
    (maxCycles : ∀ t T, IsPacking arc L t T → PackingOff K t T →
      packingOrder t T = packingOrder y D → (T.biUnion id).card ≤ (D.biUnion id).card)
    (T : Finset α) (sub : ∀ v ∈ T, v ∈ y)
    (edge : ∀ v ∈ T, arc (y.getLast pack.path.1) v) : T.card < K.card := by
  classical
  by_contra! many
  have pos := Finset.card_pos.mpr crit.nonempty
  obtain ⟨a,v,b,rfl,hv,contains⟩ := first_target (Finset.card_pos.mp (by omega)) sub
  let H := v :: b
  have hne : H ≠ [] := by simp [H]
  have pp : IsPath arc H :=
    ⟨hne,(List.nodup_append.mp pack.path.2.1).2.1,pack.path.2.2.right_of_append⟩
  have he : arc (H.getLast hne) v := by simpa [H] using edge v hv
  have eout : H.getLast hne ∉ T := by
    intro e
    have loop : arc (H.getLast hne) (H.getLast hne) := by simpa [H] using edge _ e
    exact ho loop loop
  have cardH : H.toFinset.card = H.length := List.toFinset_card_of_nodup pp.2.1
  have inH : insert (H.getLast hne) T ⊆ H.toFinset := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact List.mem_toFinset.mpr (List.getLast_mem hne)
    · exact List.mem_toFinset.mpr (contains w hw)
  have bigger := Finset.card_le_card inH
  rw [Finset.card_insert_of_notMem eout] at bigger
  have three : 3 ≤ H.length := by
    cases b with
    | nil => exact (ho he he).elim
    | cons z b =>
      cases b with
      | nil => exact (ho he (List.isChain_pair.mp pp.2.2)).elim
      | cons _ _ => simp [H]
  have cyc : IsCycleSupport arc H.toFinset := ⟨by omega,H,pp,rfl,he⟩
  have allowed := crit.longer _ cyc (by omega)
  have hpdis : Disjoint H.toFinset (D.biUnion id) := by
    apply (Finset.disjoint_biUnion_right ..).mpr
    intro C hC
    have all := pack.path_disjoint C hC
    rw [List.toFinset_append] at all
    exact (Finset.disjoint_union_left.mp all).2
  have gain : (D.biUnion id).card < ((insert H.toFinset D).biUnion id).card := by
    rw [Finset.biUnion_insert]
    change (D.biUnion id).card < (H.toFinset ∪ D.biUnion id).card
    rw [Finset.card_union_of_disjoint hpdis]
    omega
  by_cases ha : a = []
  · subst a
    change IsPacking arc L H D at pack
    change PackingOff K H D at off
    obtain ⟨z,hz⟩ := crit.nonempty
    obtain ⟨p,hp,_,hlen,hs⟩ := crit.traversal hz
    have pack' : IsPacking arc L p (insert H.toFinset D) := by
      refine ⟨hp,Finset.insert_subset allowed pack.admitted,?_,?_⟩
      · intro C hC
        rw [hs]
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact off.1.symm
        · exact (off.2 _ hC).symm
      · intro C hC X hX hne'
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact pack.path_disjoint X ((Finset.mem_insert.mp hX).resolve_left (Ne.symm hne'))
        · rcases Finset.mem_insert.mp hX with rfl | hX
          · exact (pack.path_disjoint C hC).symm
          · exact pack.pieces_disjoint _ hC _ hX hne'
    have fresh : H.toFinset ∉ D := fun h =>
      Finset.disjoint_left.mp (pack.path_disjoint _ h)
        (List.mem_toFinset.mpr (List.head_mem hne)) (List.mem_toFinset.mpr (List.head_mem hne))
    have cap := crit.bound _ _ pack'
    change N - K.card < packingOrder H D at large
    simp only [packingOrder, Finset.sum_insert fresh, hlen, cardH] at cap large
    omega
  · obtain ⟨pack',same⟩ := Rotation.cut_packing pack ha allowed
    have dis := off.1
    rw [List.toFinset_append, Finset.disjoint_union_left] at dis
    have off' : PackingOff K a (insert H.toFinset D) := by
      refine ⟨dis.1,?_⟩
      intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact dis.2
      · exact off.2 _ hC
    have sameOrder : packingOrder a (insert H.toFinset D) = packingOrder (a ++ H) D := by
      rw [pack'.order_eq_card,pack.order_eq_card,same]
    have le := maxCycles _ _ pack' off' sameOrder
    exact (Nat.not_lt_of_ge le) gain

end Thomasse
