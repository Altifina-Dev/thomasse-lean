import Thomasse.MarkedDefinitions
import Thomasse.FirstRegion
import Thomasse.Finish

namespace Thomasse

open Marked

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

theorem maximize_eligible [Fintype α] {L : Finset (Finset α)} {A S : Finset α} {B : ℕ}
    (h : Eligible arc L A B S) :
    ∃ E : Finset α, S ⊆ E ∧ MaxEligible arc L A B E := by
  classical
  let choices := (Finset.univ : Finset α).powerset.filter fun T => S ⊆ T ∧ Eligible arc L A B T
  have mem (T : Finset α) : T ∈ choices ↔ S ⊆ T ∧ Eligible arc L A B T := by simp [choices]
  obtain ⟨E,hE,maximal⟩ := choices.exists_max_image Finset.card ⟨S,(mem S).mpr ⟨by rfl,h⟩⟩
  obtain ⟨sub,elig⟩ := (mem E).mp hE
  exact ⟨E,sub,elig,fun T hT hET => (Finset.eq_of_subset_of_card_le hET
    (maximal T ((mem T).mpr ⟨sub.trans hET,hT⟩))).symm⟩

theorem IsPacking.changePath {L D : Finset (Finset α)} {p t : List α}
    (h : IsPacking arc L p D) (hp : IsPath arc t) (hoff : Disjoint t.toFinset (D.biUnion id)) :
    IsPacking arc L t D :=
  ⟨hp,h.admitted,fun _ hc => hoff.mono_right (fun _ hv => Finset.mem_biUnion.mpr ⟨_,hc,hv⟩),
    h.pieces_disjoint⟩

theorem IsPacking.sum_card {L D : Finset (Finset α)} {p : List α} (h : IsPacking arc L p D) :
    (D.biUnion id).card = ∑ C ∈ D, C.card :=
  Finset.card_biUnion (t := id) (fun _ hc _ hd hne => h.pieces_disjoint _ hc _ hd hne)

private theorem some_longEnd {W : Finset α} {p : List α} (hp : IsPath arc p)
    (hw : p.toFinset ⊆ W) : ∃ v, LongEnd arc W p.length v := by
  have hn := List.nodup_reverse.mpr hp.2.1
  have hc := (List.isChain_reverse.mpr hp.2.2 : p.reverse.IsChain (fun u v => arc v u))
  cases he : p.reverse with
  | nil => exact (hp.1 (by simpa using he)).elim
  | cons v t =>
    rw [he] at hn hc
    refine ⟨v,t,hn,hc,?_,?_⟩
    · intro w h
      exact hw (List.mem_toFinset.mpr (List.mem_reverse.mp (he ▸ h)))
    · have len := congrArg List.length he
      simpa using len.le

private theorem disjoint_union_of_off {A : Finset α} {p : List α} {D : Finset (Finset α)}
    (h : PackingOff A p D) : Disjoint (D.biUnion id) A :=
  Finset.disjoint_left.mpr fun _ hx => by
    obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (h.2 C hC) hx

/-- Second application of the entrance lemma, followed by degree equality and insertion. -/
theorem contradiction_of_first_region [Fintype α] {N k d : ℕ} {L : Finset (Finset α)}
    (orient : IsOriented arc) (deg : MinOut arc d) (hN : N ≤ 2*d+1)
    (bound : PackingBound arc N L) (allowed : ∀ C, IsCycleSupport arc C → k < C.card → C ∈ L)
    (genuine : ∀ C ∈ L, IsCycleSupport arc C) (obs : Obstruction arc L N k)
    (r : FirstRegion arc L N k d)
    (incoming : ∃ v ∉ r.U, ∃ u ∈ r.U, arc v u)
    (ih : ∀ (S : Finset α), S.Nonempty → (∃ v, v ∉ S) → ∀ n,
      MinOut (fun a b : S => arc a.val b.val) n → StrictStatement (fun a b : S => arc a.val b.val) n) :
    False := by
  classical
  let S := r.D.biUnion id
  let B := N-k+1
  obtain ⟨u,hu⟩ := r.nonempty
  obtain ⟨p,hp,hlen,hsub⟩ := r.starts u hu
  have Ssep : Disjoint S r.U := disjoint_union_of_off r.offU
  have onU := r.pack.changePath hp (Ssep.symm.mono_left hsub)
  have hSk : S.card+k ≤ N := by
    have h := bound _ _ onU
    unfold packingOrder at h
    rw [hlen,← r.pack.sum_card] at h
    dsimp [S]
    omega
  have hN' : N < B+k := by dsimp [B]; omega
  have first : Eligible arc L r.U B S := by
    let y := r.y.take (B-S.card)
    have ops := r.large
    unfold packingOrder at ops
    rw [← r.pack.sum_card] at ops
    change N-k < r.y.length+S.card at ops
    have hlen : y.length = B-S.card := by simp [y,B]; omega
    have pos : 0 < B-S.card := by dsimp [B]; omega
    have sub : y.toFinset ⊆ r.y.toFinset := by
      intro w hw
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hw))
    have yy : IsPath arc y := ⟨fun hh => by simp [hh] at hlen; omega,
      (List.take_sublist ..).nodup r.pack.path.2.1,r.pack.path.2.2.take _⟩
    have py : IsPacking arc L y r.D :=
      ⟨yy,r.pack.admitted,fun C hc => (r.pack.path_disjoint C hc).mono_left sub,r.pack.pieces_disjoint⟩
    exact ⟨y,r.D,py,⟨r.offU.1.mono_left sub,r.offU.2⟩,rfl,
      by unfold packingOrder; rw [← r.pack.sum_card,hlen]; change B-S.card+S.card=B; omega⟩
  obtain ⟨E,hSE,maxE⟩ := maximize_eligible first
  obtain ⟨y,D,pack,off,hDE,hB⟩ := maxE.1
  have hE : E.card = ∑ C ∈ D, C.card := hDE ▸ pack.sum_card
  have EU : Disjoint E r.U := hDE ▸ disjoint_union_of_off off
  let x := N-E.card
  let q := x-k+1
  let W := Finset.univ \ (r.U ∪ E)
  have hEk : E.card+k ≤ N := by
    have h := bound _ _ (pack.changePath hp ((hDE.symm ▸ EU).symm.mono_left hsub))
    unfold packingOrder at h
    rw [hlen,← hE] at h
    omega
  have hq : 0 < q := by dsimp [q]; omega
  have lenY : y.length = q := by
    unfold packingOrder at hB
    rw [← hE] at hB
    dsimp [B] at hB
    dsimp [q,x]
    omega
  have WU : Disjoint W r.U := Finset.disjoint_left.mpr fun v hv h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)
  have WE : Disjoint W E := Finset.disjoint_left.mpr fun v hv h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h)
  have subY : y.toFinset ⊆ W := by
    intro v hv
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hin
    rcases Finset.mem_union.mp hin with h | h
    · exact Finset.disjoint_left.mp off.1 hv h
    · obtain ⟨C,hC,hvC⟩ := Finset.mem_biUnion.mp (hDE.symm ▸ h)
      exact Finset.disjoint_left.mp (pack.path_disjoint C hC) hv hvC
  have seed : ∃ v, LongEnd arc W q v := lenY ▸ some_longEnd pack.path subY
  have partition (v : α) : v ∈ r.U ∨ v ∈ E ∨ v ∈ W := by
    by_cases hu : v ∈ r.U
    · exact Or.inl hu
    by_cases he : v ∈ E
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (by simp [W,hu,he]))
  have starts : ∀ u ∈ r.U, ∃ p, IsPath arc p ∧ p.head? = some u ∧ p.length = k ∧ p.toFinset ⊆ r.U := by
    intro j hj
    obtain ⟨t,ht,hl,hs⟩ := r.starts j hj
    exact ⟨_,ht,rfl,hl,hs⟩
  have outW : ∀ v, LongEnd arc W q v → ∀ w, arc v w → w ∈ W ∨ w ∈ E \ r.M := by
    intro v hv w edge
    obtain ⟨s,hs,hm,hslen⟩ := hv.truncate hq
    let P := s ++ [v]
    have ps : P.toFinset ⊆ W := fun z hz => hm z (List.mem_toFinset.mp hz)
    have plen : P.length = q := by simpa [P] using hslen
    have current := pack.changePath hs ((hDE.symm ▸ WE).mono_left ps)
    rcases partition w with wU | wE | wW
    · obtain ⟨t,ht,hlen,sub⟩ := r.starts w wU
      have joined := hs.join ht ((WU.mono_left ps).mono_right sub)
        (by simpa using edge)
      have suball : Disjoint (P ++ w :: t).toFinset (D.biUnion id) := by
        rw [List.toFinset_append,hDE,Finset.disjoint_union_left]
        exact ⟨WE.mono_left ps,EU.symm.mono_left sub⟩
      have h := bound _ _ (pack.changePath joined suball)
      unfold packingOrder at h
      rw [List.length_append,show (s++[v]).length=q from plen,hlen,← hE] at h
      dsimp [q,x] at h
      omega
    · right
      apply Finset.mem_sdiff.mpr
      refine ⟨wE,?_⟩
      intro wM
      obtain ⟨t,ht,hk,tU,final⟩ := r.enters w wM
      have mark : Mark arc E P w := Or.inr ⟨wE,v,by simp [P],edge⟩
      have pB : packingOrder P D = B := by unfold packingOrder; rw [plen,← hE]; dsimp [q,x,B]; omega
      have dis : Disjoint t.toFinset (P.toFinset ∪ E) :=
        Finset.disjoint_union_right.mpr ⟨(WU.symm.mono_left tU).mono_right ps, EU.symm.mono_left tU⟩
      apply obs starts hN' maxE current ⟨WU.mono_left ps,off.2⟩ hDE pB mark ht hk dis (Or.inl tU)
      exact ⟨_,List.getLast?_eq_some_getLast ht.1,final⟩
    · exact Or.inl wW
  have cardSE := Finset.card_le_card hSE
  have lower := r.lower
  change N-S.card-k ≤ _ at lower
  apply contradiction_of_separation (x := x) (q := q) (D := D) (W := W)
    orient deg hN bound allowed pack.admitted
    (fun C hc => genuine C (pack.admitted hc)) pack.pieces_disjoint
    (by rw [hDE]; dsimp [x]; omega) (by dsimp [x]; omega) r.nonempty
    (hDE.symm ▸ EU.symm) (hDE.symm ▸ WE) WU (hDE.symm ▸ partition)
    (hDE.symm ▸ r.boundary.trans hSE) r.small r.exits r.strong incoming hq
    (by dsimp [q,x]; omega) seed (hDE.symm ▸ outW) ih

end Thomasse
