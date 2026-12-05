import Thomasse.Exterior
import Thomasse.Splice

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

private theorem greedy_from {a : ℕ} {C : Finset α} (ho : IsOriented arc)
    (degree : ∀ v ∈ C, ∃ T : Finset α, T ⊆ C ∧ a ≤ T.card ∧ ∀ w ∈ T, arc v w)
    {c : α} (hc : c ∈ C) : ∃ t : List α, IsPath arc (c::t) ∧
      (c::t).toFinset ⊆ C ∧ a+1 ≤ (c::t).length := by
  classical
  let P (n : ℕ) := ∃ t : List α, IsPath arc (c :: t) ∧ (c :: t).toFinset ⊆ C ∧ t.length = n
  have base : P 0 := ⟨[],by simp [IsPath],by simpa,rfl⟩
  obtain ⟨t,hp,hsub,hmax⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le C.card) base
  let p := c :: t
  let v := p.getLast hp.1
  have hv : v ∈ p.toFinset := List.mem_toFinset.mpr (List.getLast_mem hp.1)
  obtain ⟨T,hTC,ha,edge⟩ := degree v (hsub hv)
  have all : T ⊆ p.toFinset := by
    intro w hw
    by_contra hmiss
    have dist : Disjoint p.toFinset [w].toFinset := by simpa using hmiss
    have pp : IsPath arc (p ++ [w]) := hp.join (by simp [IsPath]) dist (edge w hw)
    have sub : (p ++ [w]).toFinset ⊆ C := by
      rw [List.toFinset_append,Finset.union_subset_iff]
      exact ⟨hsub,by simpa using hTC hw⟩
    have hlen := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup pp.2.1,List.length_append] at hlen
    have ok : P (t ++ [w]).length := ⟨t ++ [w],pp,sub,rfl⟩
    have := Nat.le_findGreatest (P := P)
      (show (t ++ [w]).length ≤ C.card by simp [p] at hlen ⊢; omega) ok
    simp only [List.length_append,List.length_singleton] at this
    omega
  have notSelf : v ∉ T := fun h => ho (edge v h) (edge v h)
  have card := Finset.card_le_card (Finset.insert_subset hv all)
  rw [Finset.card_insert_of_notMem notSelf,List.toFinset_card_of_nodup hp.2.1] at card
  exact ⟨t,hp,hsub,by omega⟩

private theorem path_inside_closed {U C : Finset α}
    (closed : ∀ u ∈ C, ∀ v ∈ U, arc u v → v ∈ C)
    {w : α} {t : List α} (hc : w ∈ C) (ch : (w::t).IsChain arc)
    (sub : (w::t).toFinset ⊆ U) : (w::t).toFinset ⊆ C := by
  induction t generalizing w with
  | nil => simpa using hc
  | cons v t ih =>
    obtain ⟨edge,ht⟩ := List.isChain_cons_cons.mp ch
    have hs : (v::t).toFinset ⊆ U := fun z hz => sub
      (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hz)))
    have ht' := ih (closed w hc v (hs (by simp)) edge) ht hs
    intro z hz
    rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | h
    · exact hc
    · exact ht' (List.mem_toFinset.mpr h)

/-- A closed set disjoint from the critical cycle yields a long entry followed
by a greedy path. A closed set meeting the cycle contains the whole reachable region. -/
theorem first_region_strong {U K : Finset α} {k a : ℕ} (ho : IsOriented arc)
    (hk : 0 < k) (hku : K ⊆ U)
    (ends : ∀ v ∈ K, LongEnd arc K k v)
    (span : ∀ v ∈ K, ∃ t : List α, IsPath arc (v::t) ∧ (v::t).toFinset = K)
    (least : ∀ R ⊆ U, K ⊆ R → (∀ u ∈ R, ∀ v ∈ U, arc u v → v ∈ R) → U ⊆ R)
    (degree : ∀ u ∈ U, ∃ T : Finset α, T ⊆ U ∧ a ≤ T.card ∧ ∀ w ∈ T, arc u w)
    (bound : ∀ p, IsPath arc p → p.toFinset ⊆ U → p.length ≤ k+a) :
    ∀ C ⊆ U, C.Nonempty → C ≠ U → ∃ c ∈ C, ∃ v ∈ U, v ∉ C ∧ arc c v := by
  classical
  intro C hCU hne proper
  by_contra! noexit
  have closed (u) (hu : u ∈ C) (v) (hv : v ∈ U) (e : arc u v) : v ∈ C := by
    by_contra h
    exact noexit u hu v hv h e
  have dis : Disjoint K C := Finset.disjoint_left.mpr (by
    intro z hz hzc
    obtain ⟨t,hp,hs⟩ := span z hz
    have hsub : (z::t).toFinset ⊆ U := hs ▸ hku
    have KC : K ⊆ C := hs ▸ path_inside_closed closed hzc hp.2.2 hsub
    exact proper (Finset.Subset.antisymm hCU (least C hCU KC closed)))
  have hin : K ⊆ U \ C := fun z hz =>
    Finset.mem_sdiff.mpr ⟨hku hz,Finset.disjoint_left.mp dis hz⟩
  obtain ⟨R,hKR,hRW,hclose,hends,_⟩ := least_region_of_long_ends hin ends
  have hRU : R ⊆ U := hRW.trans Finset.sdiff_subset
  have hRC : Disjoint R C := Finset.disjoint_left.mpr
    (fun z hz => (Finset.mem_sdiff.mp (hRW hz)).2)
  have pen : ∃ u ∈ R, ∃ v ∈ C, arc u v := by
    by_contra! h
    have sub := least R hRU hKR (by
      intro u hu v hv edge
      have hvc : v ∉ C := fun hvc => h u hu v hvc edge
      exact hclose u hu v (Finset.mem_sdiff.mpr ⟨hv,hvc⟩) edge)
    obtain ⟨z,hz⟩ := hne
    exact Finset.disjoint_left.mp hRC (sub (hCU hz)) hz
  obtain ⟨u,hu,v,hv,edge⟩ := pen
  obtain ⟨t,hp,hm,hk'⟩ := (hends u hu).truncate hk
  have hs : (t ++ [u]).toFinset ⊆ R := fun z hz => hm z (List.mem_toFinset.mp hz)
  have degC (z) (hz : z ∈ C) : ∃ T : Finset α, T ⊆ C ∧ a ≤ T.card ∧ ∀ w ∈ T, arc z w := by
    obtain ⟨T,hT,ha,he⟩ := degree z (hCU hz)
    exact (show ∃ T : Finset α, T ⊆ C ∧ a ≤ T.card ∧ ∀ w ∈ T, arc z w from
      ⟨T,fun w hw => closed z hz w (hT hw) (he w hw),ha,he⟩)
  obtain ⟨b,hb,hbc,big⟩ := greedy_from ho degC hv
  have path := hp.join hb ((hRC.mono_left hs).mono_right hbc) (by simpa using edge)
  have allU : ((t ++ [u]) ++ (v::b)).toFinset ⊆ U := by
    rw [List.toFinset_append,Finset.union_subset_iff]
    exact ⟨hs.trans hRU,hbc.trans hCU⟩
  have cap := bound _ path allU
  simp only [List.length_append,List.length_singleton] at cap
  omega

end Thomasse
