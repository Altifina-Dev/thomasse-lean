import Thomasse.Exterior

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

private theorem longest_reversed {W : Finset α} {q : ℕ}
    (seed : ∃ v, LongEnd arc W q v) :
    ∃ v t, IsPath (fun u w => arc w u) (v::t) ∧ (∀ z ∈ v::t, z ∈ W) ∧
      q ≤ t.length+1 ∧
      ∀ w (u : List α), IsPath (fun a b => arc b a) (w::u) →
        (∀ z ∈ w::u, z ∈ W) → u.length ≤ t.length := by
  classical
  let P (n : ℕ) := ∃ (v : α) (t : List α), IsPath (fun a b => arc b a) (v::t) ∧
    (∀ z ∈ v::t, z ∈ W) ∧ t.length = n
  have bound {n} (h : P n) : n ≤ W.card := by
    obtain ⟨v,t,hp,hm,rfl⟩ := h
    have sub : (v :: t).toFinset ⊆ W := fun z hz => hm z (List.mem_toFinset.mp hz)
    have b := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup hp.2.1, List.length_cons] at b
    omega
  obtain ⟨w,u,hn,hch,hm,hl⟩ := seed
  have ok : P u.length := ⟨_,_,⟨by simp,hn,hch⟩,hm,rfl⟩
  obtain ⟨v,t,hp,ht,hmax⟩ := Nat.findGreatest_spec (bound ok) ok
  have le := Nat.le_findGreatest (bound ok) ok
  refine ⟨v,t,hp,ht,by omega,?_⟩
  intro a p pp ps
  have good : P p.length := ⟨_,_,pp,ps,rfl⟩
  exact hmax.symm ▸ Nat.le_findGreatest (bound good) good

private theorem cycle_gives_ends {C : Finset α} (h : IsCycleSupport arc C) :
    ∀ v ∈ C, LongEnd arc C C.card v := by
  intro v hv
  obtain ⟨p,hp,he,hs,_⟩ := h.end_at hv
  obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp he
  refine ⟨t.reverse, ?_, ?_, ?_, ?_⟩
  · simpa using List.nodup_reverse.mpr hp.2.1
  · simpa using (List.isChain_reverse.mpr hp.2.2 :
      (t ++ [v]).reverse.IsChain (fun u w => arc w u))
  · intro z hz
    rw [← hs, List.mem_toFinset]
    simpa [List.mem_cons, or_comm] using hz
  · rw [← hs, List.toFinset_card_of_nodup hp.2.1]
    simp

/-- Starting from a path whose end must have b targets, take a longest path.
Some target lies beyond its last q-2 earlier vertices, giving a cycle of order at least q. -/
theorem long_cycle_of_end_degree {W : Finset α} {q b : ℕ} (orient : IsOriented arc)
    (hq : 2 ≤ q) (hb : q-1 ≤ b) (seed : ∃ v, LongEnd arc W q v)
    (deg : ∀ v, LongEnd arc W q v → ∃ B : Finset α, B ⊆ W ∧ b ≤ B.card ∧
      ∀ z ∈ B, arc v z) :
    ∃ C : Finset α, C ⊆ W ∧ IsCycleSupport arc C ∧ q ≤ C.card := by
  classical
  obtain ⟨v,t,hp,hm,hl,maximal⟩ := longest_reversed seed
  obtain ⟨B,hw,hb',edge⟩ := deg v ⟨t,hp.2.1,hp.2.2,hm,hl⟩
  have inside : ∀ z ∈ B, z ∈ t := by
    intro z hz
    by_contra ht
    have hzv : z ≠ v := by rintro rfl; exact orient (edge _ hz) (edge _ hz)
    have hf : z ∉ v :: t := fun h => (List.mem_cons.mp h).elim hzv ht
    have pp : IsPath (fun a b => arc b a) (z :: v :: t) :=
      ⟨by simp, List.nodup_cons.mpr ⟨hf,hp.2.1⟩, .cons_cons (edge _ hz) hp.2.2⟩
    have up := maximal z (v :: t) pp (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hw hz
      · exact hm a ha)
    simp only [List.length_cons] at up
    omega
  have hex : ∃ z ∈ B, z ∉ t.take (q-2) := by
    by_contra! h
    have sub : B ⊆ (t.take (q-2)).toFinset := fun z hz => List.mem_toFinset.mpr (h z hz)
    have hsize := (Finset.card_le_card sub).trans (t.take (q-2)).toFinset_card_le
    simp only [List.length_take] at hsize
    omega
  obtain ⟨z,hz,hfar⟩ := hex
  have hd : z ∈ t.drop (q-2) := by
    have h := inside z hz
    rw [← List.take_append_drop (q-2) t, List.mem_append] at h
    exact h.resolve_left hfar
  obtain ⟨s,r,hr⟩ := List.mem_iff_append.mp hd
  let mid := t.take (q-2) ++ s
  have decomp : t = mid ++ z :: r := by
    calc t = t.take (q-2) ++ t.drop (q-2) := (List.take_append_drop ..).symm
         _ = mid ++ z :: r := by rw [hr]; simp [mid]
  let seg := v :: (mid ++ [z])
  have prefixSeg : seg <+: v::t := ⟨r, by rw [decomp]; simp [seg]⟩
  have pn : seg.Nodup := prefixSeg.sublist.nodup hp.2.1
  have pc := hp.2.2.prefix prefixSeg
  have ml : q-2 ≤ mid.length := by simp [mid]; omega
  have nz : mid ≠ [] := by
    intro h
    have rev : arc z v := by simpa [seg,h] using pc
    exact orient (edge _ hz) rev
  let C := seg.toFinset
  have size : C.card = mid.length+2 := by
    rw [show C = seg.toFinset from rfl, List.toFinset_card_of_nodup pn]
    simp [seg, Nat.add_assoc]
  have path : IsPath arc seg.reverse := ⟨by simp [seg], List.nodup_reverse.mpr pn,
    List.isChain_reverse.mpr pc⟩
  refine ⟨C, ?_, ⟨by have := List.length_pos_iff.mpr nz; omega,
    seg.reverse,path,by simp [C],?_⟩, by omega⟩
  · intro a ha
    exact hm a (prefixSeg.sublist.subset (List.mem_toFinset.mp ha))
  · simpa [seg] using edge z hz

/-- The nonempty closed second exterior region in Section 2, including q=1. -/
theorem closed_region_of_end_degree {W : Finset α} {q b : ℕ} (orient : IsOriented arc)
    (hq : 0 < q) (hb : q-1 ≤ b) (seed : ∃ v, LongEnd arc W q v)
    (deg : ∀ v, LongEnd arc W q v → ∃ B : Finset α, B ⊆ W ∧ b ≤ B.card ∧
      ∀ z ∈ B, arc v z) :
    ∃ V : Finset α, V.Nonempty ∧ V ⊆ W ∧ (∀ u ∈ V, ∀ v ∈ W, arc u v → v ∈ V) ∧
      (∀ u ∈ V, LongEnd arc W q u) ∧
      (∀ u ∈ V, ∃ B : Finset α, B ⊆ V ∧ b ≤ B.card ∧ ∀ z ∈ B, arc u z) := by
  have region : ∃ V : Finset α, V.Nonempty ∧ V ⊆ W ∧
      (∀ u ∈ V, ∀ v ∈ W, arc u v → v ∈ V) ∧ ∀ v ∈ V, LongEnd arc W q v := by
    by_cases one : q=1
    · subst q
      obtain ⟨v,t,_,_,hm,_⟩ := seed
      refine ⟨W, ⟨v, hm _ List.mem_cons_self⟩, Finset.Subset.refl _, fun _ _ _ hz _ => hz, ?_⟩
      intro u hu
      exact ⟨[], by simp, by simp, by simpa using hu, by simp⟩
    · obtain ⟨C,hcw,hC,hsize⟩ := long_cycle_of_end_degree orient (by omega) hb seed deg
      have neC : C.Nonempty := Finset.card_pos.mp (by omega)
      apply closed_region_of_long_ends neC hcw
      intro v hv
      obtain ⟨t,hn,hch,hm,hl⟩ := cycle_gives_ends hC v hv
      exact ⟨t,hn,hch,hm,hsize.trans hl⟩
  obtain ⟨V,hV,hVW,closed,ends⟩ := region
  refine ⟨V,hV,hVW,closed,ends,?_⟩
  intro u hu
  obtain ⟨B,hBW,hcard,he⟩ := deg u (ends u hu)
  exact ⟨B, fun v hv => closed u hu v (hBW hv) (he v hv), hcard, he⟩

end Thomasse
