import Thomasse.MarkedDefinitions
import Thomasse.RotationSuffix

namespace Thomasse.Marked

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

def support (p : List α) (D : Finset (Finset α)) := p.toFinset ∪ D.biUnion id

theorem disjoint_support {p : List α} {D : Finset (Finset α)} {U : Finset α} :
    Disjoint (support p D) U ↔ PackingOff U p D := by
  simp only [support, PackingOff, Finset.disjoint_union_left, Finset.disjoint_biUnion_left, id_eq]

theorem join_path {p q : List α} {s : α} (hp : IsPath arc p) (hq : IsPath arc q)
    (dis : Disjoint p.toFinset q.toFinset) (enter : Enters arc p s)
    (start : q.head? = some s) : IsPath arc (p ++ q) := by
  refine ⟨by simp [hp.1], List.nodup_append.mpr ⟨hp.2.1, hq.2.1, ?_⟩, ?_⟩
  · intro a ha b hb he
    subst b
    exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  · obtain ⟨u, hend, edge⟩ := enter
    apply hp.2.2.append hq.2.2
    intro a ha b hb
    simp [hend] at ha
    simp [start] at hb
    subst a
    subst b
    exact edge

theorem prepend {p t : List α} {L D : Finset (Finset α)} {s : α}
    (h : IsPacking arc L p D) (ht : IsPath arc t) (enter : Enters arc t s)
    (start : p.head? = some s) (off : Disjoint t.toFinset (support p D)) :
    IsPacking arc L (t ++ p) D := by
  obtain ⟨path_off, cycles_off⟩ := Finset.disjoint_union_right.mp off
  refine ⟨join_path ht h.path path_off enter start, h.admitted, ?_, h.pieces_disjoint⟩
  intro C hC
  rw [List.toFinset_append, Finset.disjoint_union_left]
  exact ⟨(Finset.disjoint_biUnion_right ..).mp cycles_off C hC, h.path_disjoint C hC⟩

/-- A representation of a fixed support as residual cycles beside a path with a fixed start. -/
def PackedFrom (arc : α → α → Prop) (L : Finset (Finset α)) (s : α) (F : Finset α) : Prop :=
  ∃ p D, IsPacking arc L p D ∧ p.head? = some s ∧ support p D = F

theorem PackedFrom.cap {L} {s : α} {F : Finset α} {t : List α} {N : ℕ}
    (h : PackedFrom arc L s F) (bound : PackingBound arc N L) (ht : IsPath arc t)
    (enter : Enters arc t s) (dis : Disjoint t.toFinset F) : t.length + F.card ≤ N := by
  obtain ⟨p, D, pack, hs, rfl⟩ := h
  have hcap := bound _ _ (prepend pack ht enter hs dis)
  change t.length + (p.toFinset ∪ D.biUnion id).card ≤ N
  rw [← pack.order_eq_card]
  simpa [packingOrder, Nat.add_assoc] using hcap

/-- A witness prefix enters the same start as the incoming path. Its length
accounts for all vertices of the original witness left outside the packing. -/
structure State (arc : α → α → Prop) (L : Finset (Finset α)) (A S : Finset α)
    (B : ℕ) (t : List α) (s : α) (F : Finset α) (y : List α) : Prop where
  packed : PackedFrom arc L s F
  covered : S ⊆ F
  offA : Disjoint F A
  path : IsPath arc y
  enters : Enters arc y s
  prefixOffA : Disjoint y.toFinset A
  prefixOffF : Disjoint y.toFinset F
  prefixOffT : Disjoint y.toFinset t.toFinset
  incomingOff : Disjoint t.toFinset F
  order : y.length + F.card = B

private theorem split_nodup {a b : List α} (h : (a ++ b).Nodup) :
    Disjoint a.toFinset b.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (List.nodup_append.mp h).2.2 _ (List.mem_toFinset.mp hx) _ (List.mem_toFinset.mp hy) rfl

/-- Opening the marked suffix of the witness path, or opening its marked residual cycle. -/
theorem state_of_mark {L : Finset (Finset α)} {A S : Finset α} {B N k : ℕ}
    {s : α} {t y : List α} {D : Finset (Finset α)}
    (bound : PackingBound arc N L) (genuine : ∀ C ∈ L, IsCycleSupport arc C)
    (large : N < B+k) (pack : IsPacking arc L y D) (away : PackingOff A y D)
    (cover : D.biUnion id = S) (order : packingOrder y D = B)
    (mark : Mark arc S y s) (ht : IsPath arc t) (tlen : k ≤ t.length) (te : Enters arc t s)
    (dis : Disjoint t.toFinset (y.toFinset ∪ S)) :
    ∃ F pre, State arc L A S B t s F pre := by
  subst S
  obtain ⟨ty, tS⟩ := Finset.disjoint_union_right.mp dis
  have yS : Disjoint y.toFinset (D.biUnion id) :=
    (Finset.disjoint_biUnion_right ..).mpr pack.path_disjoint
  have SA : Disjoint (D.biUnion id) A := (Finset.disjoint_biUnion_left ..).mpr away.2
  rcases mark with hmem | ⟨hmem, ye⟩
  · obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hmem
    have nd := List.nodup_append.mp pack.path.2.1
    have chains := List.isChain_append.mp pack.path.2.2
    have subp : IsPath arc (s :: b) := ⟨by simp, nd.2.1, chains.2.1⟩
    have full : (a ++ s :: b).toFinset = a.toFinset ∪ (s :: b).toFinset := List.toFinset_append
    rw [full, Finset.disjoint_union_right] at ty
    rw [full, Finset.disjoint_union_left] at yS
    have yp := away.1
    rw [full, Finset.disjoint_union_left] at yp
    have packed : IsPacking arc L (s :: b) D :=
      ⟨subp, pack.admitted, (Finset.disjoint_biUnion_right ..).mp yS.2, pack.pieces_disjoint⟩
    let F := support (s :: b) D
    have repr : PackedFrom arc L s F := ⟨_, D, packed, rfl, rfl⟩
    have tF : Disjoint t.toFinset F := Finset.disjoint_union_right.mpr ⟨ty.2, tS⟩
    have cap := repr.cap bound ht te tF
    have total : a.length + F.card = B := by
      change a.length + ((s :: b).toFinset ∪ D.biUnion id).card = B
      rw [← packed.order_eq_card, ← order]
      simp [packingOrder, Nat.add_assoc]
    have ha : a ≠ [] := by
      intro eq
      rw [eq] at total
      simp at total
      omega
    refine ⟨F, a, repr, Finset.subset_union_right, Finset.disjoint_union_left.mpr ⟨yp.2, SA⟩,
      ⟨ha, nd.1, chains.1⟩, ?_, yp.1, Finset.disjoint_union_right.mpr
        ⟨split_nodup pack.path.2.1, yS.1⟩, ty.1.symm, tF, total⟩
    refine ⟨a.getLast ha, List.getLast?_eq_some_getLast ha, chains.2.2 _ ?_ _ (by simp)⟩
    simp [List.getLast?_eq_some_getLast ha]
  · obtain ⟨C, hC, sc⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨p, hp, start, pcs, _⟩ := (genuine C (pack.admitted hC)).open_at sc
    have packed : IsPacking arc L p (D.erase C) := by
      refine ⟨hp, (Finset.erase_subset ..).trans pack.admitted, ?_, ?_⟩
      · intro H hH
        rw [pcs]
        exact pack.pieces_disjoint C hC H (Finset.mem_erase.mp hH).2 (Finset.mem_erase.mp hH).1.symm
      · intro H hH J hJ
        exact pack.pieces_disjoint H (Finset.mem_erase.mp hH).2 J (Finset.mem_erase.mp hJ).2
    have split : C ∪ (D.erase C).biUnion id = D.biUnion id := by
      rw [← Finset.insert_erase hC, Finset.biUnion_insert]
      simp
    have repr : PackedFrom arc L s (D.biUnion id) :=
      ⟨p, D.erase C, packed, by simp [List.head?_eq_some_head hp.1, start],
        by simpa [support, pcs] using split⟩
    refine ⟨D.biUnion id, y, repr, Finset.Subset.rfl, SA, pack.path, ye, away.1, yS,
      ty.symm, tS, ?_⟩
    rw [← order, pack.order_eq_card, Finset.card_union_of_disjoint yS,
      List.toFinset_card_of_nodup pack.path.2.1]

theorem append_path {p q : List α} {L D : Finset (Finset α)} {s : α}
    (h : IsPacking arc L p D) (hq : IsPath arc q) (enter : Enters arc p s)
    (start : q.head? = some s) (off : Disjoint q.toFinset (support p D)) :
    IsPacking arc L (p ++ q) D := by
  obtain ⟨path_off, cycles_off⟩ := Finset.disjoint_union_right.mp off
  refine ⟨join_path h.path hq path_off.symm enter start, h.admitted, ?_, h.pieces_disjoint⟩
  intro C hC
  rw [List.toFinset_append, Finset.disjoint_union_left]
  exact ⟨h.path_disjoint C hC, (Finset.disjoint_biUnion_right ..).mp cycles_off C hC⟩

theorem max_state {L : Finset (Finset α)} {A S : Finset α} {B N : ℕ} {t : List α} {s : α}
    (bound : PackingBound arc N L) (ht : IsPath arc t) (te : Enters arc t s)
    (existsState : ∃ F y, State arc L A S B t s F y) :
    ∃ F y, State arc L A S B t s F y ∧
      ∀ F' y', State arc L A S B t s F' y' → F'.card ≤ F.card := by
  classical
  let orders := (Finset.range (N+1)).filter fun n =>
    ∃ F y, State arc L A S B t s F y ∧ F.card = n
  have mem_order {F y} (state : State arc L A S B t s F y) : F.card ∈ orders := by
    have cap := state.packed.cap bound ht te state.incomingOff
    exact Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr (by omega), F, y, state, rfl⟩
  obtain ⟨F₀, y₀, st₀⟩ := existsState
  obtain ⟨F, y, st, card⟩ :=
    (Finset.mem_filter.mp (orders.max'_mem ⟨_, mem_order st₀⟩)).2
  exact ⟨F, y, st, fun _ _ h' => card ▸ orders.le_max' _ (mem_order h')⟩

private theorem append_support (p q : List α) (D : Finset (Finset α)) :
    support (p ++ q) D = q.toFinset ∪ support p D := by
  simp only [support, List.toFinset_append]
  ac_rfl

/-- A fresh target increases the support by one. The incoming path forces a
nonempty suffix of the witness to survive the deletion of its first vertex. -/
theorem State.extend {L : Finset (Finset α)} {A S F : Finset α} {B N k : ℕ}
    {t y : List α} {s v : α} (st : State arc L A S B t s F y)
    (ht : IsPath arc t) (te : Enters arc t s) (tl : k ≤ t.length)
    (bound : PackingBound arc N L) (large : N < B+k)
    {p D} (pack : IsPacking arc L p D) (start : p.head? = some s) (eqF : support p D = F)
    (ve : Enters arc p v) (vA : v ∉ A) (vF : v ∉ F) (vy : v ∉ y) (vt : v ∉ t) :
    State arc L A S B t s (insert v F) y.tail := by
  have single : IsPath arc [v] := by simp [IsPath]
  have newpack := append_path pack single ve rfl (by simpa [eqF] using vF)
  have newstart : (p ++ [v]).head? = some s := by
    cases p with
    | nil => simp at start
    | cons => exact start
  have newF : support (p ++ [v]) D = insert v F := by rw [append_support, eqF]; simp
  have repr : PackedFrom arc L s (insert v F) := ⟨_, _, newpack, newstart, newF⟩
  have tOff : Disjoint t.toFinset (insert v F) := by
    simp [Finset.disjoint_insert_right, vt, st.incomingOff]
  have cap := repr.cap bound ht te tOff
  have gc := Finset.card_insert_of_notMem vF
  have total := st.order
  cases y with
  | nil => exact (st.path.1 rfl).elim
  | cons a rest =>
    have len : 0 < rest.length := by simp only [List.length_cons] at total; omega
    have hrest := List.length_pos_iff.mp len
    have restsub : rest.toFinset ⊆ (a :: rest).toFinset := by simp
    have restv : v ∉ rest := by simpa using (fun h => vy (List.mem_cons_of_mem _ h))
    have remF := Finset.disjoint_of_subset_left restsub st.prefixOffF
    refine ⟨repr, st.covered.trans (Finset.subset_insert ..), ?_,
      ⟨hrest, (List.nodup_cons.mp st.path.2.1).2, st.path.2.2.tail⟩, ?_,
      Finset.disjoint_of_subset_left restsub st.prefixOffA, ?_,
      Finset.disjoint_of_subset_left restsub st.prefixOffT, tOff, ?_⟩
    · simp [Finset.disjoint_insert_left, vA, st.offA]
    · obtain ⟨u, he, edge⟩ := st.enters
      refine ⟨u, ?_, edge⟩
      change rest.getLast? = some u
      rw [List.getLast?_eq_some_getLast st.path.1, List.getLast_cons hrest] at he
      rwa [List.getLast?_eq_some_getLast hrest]
    · change Disjoint rest.toFinset (insert v F)
      simp [Finset.disjoint_insert_right, restv, remF]
    · simp only [List.length_cons] at total
      change rest.length + (insert v F).card = B
      omega

omit [DecidableEq α] in
private theorem same_end {p : List α} (a : List α) (hp : p ≠ []) :
    (a ++ p).getLast? = p.getLast? := by
  rw [List.getLast?_eq_some_getLast (by simp [hp]), List.getLast?_eq_some_getLast hp,
    List.getLast_append_of_ne_nil _ hp]

private theorem prepend_support (a p : List α) (D : Finset (Finset α)) :
    support (a ++ p) D = a.toFinset ∪ support p D := by
  simp [support, Finset.union_assoc]

private theorem three_paths {a p q : List α} {L D : Finset (Finset α)} {s v : α}
    (pack : IsPacking arc L p D) (start : p.head? = some s)
    (ha : IsPath arc a) (ae : Enters arc a s) (aF : Disjoint a.toFinset (support p D))
    (hq : IsPath arc q) (qs : q.head? = some v) (pe : Enters arc p v)
    (qa : Disjoint q.toFinset a.toFinset) (qF : Disjoint q.toFinset (support p D)) :
    IsPacking arc L ((a ++ p) ++ q) D := by
  have left := prepend pack ha ae start aF
  refine append_path left hq ?_ qs ?_
  · simpa only [Enters, same_end a pack.path.1] using pe
  · rw [prepend_support, Finset.disjoint_union_right]
    exact ⟨qa, qF⟩

private theorem three_order {a p q : List α} {L D : Finset (Finset α)}
    (pack : IsPacking arc L p D) :
    packingOrder ((a ++ p) ++ q) D = a.length + (support p D).card + q.length := by
  change _ = a.length + (p.toFinset ∪ D.biUnion id).card + q.length
  rw [← pack.order_eq_card]
  simp only [packingOrder, List.length_append]
  omega

theorem State.no_entry_A {L : Finset (Finset α)} {A S F : Finset α} {B N k : ℕ}
    {t y : List α} {s v : α} (st : State arc L A S B t s F y)
    (stretch : ∀ u ∈ A, ∃ q, IsPath arc q ∧ q.head? = some u ∧ q.length = k ∧ q.toFinset ⊆ A)
    (bound : PackingBound arc N L) (large : N < B+k)
    {p D} (pack : IsPacking arc L p D) (start : p.head? = some s) (eqF : support p D = F)
    (ve : Enters arc p v) : v ∉ A := by
  intro va
  obtain ⟨q, hq, qs, qlen, qA⟩ := stretch v va
  subst F
  have bigger := three_paths pack start st.path st.enters st.prefixOffF hq qs ve
    (Finset.disjoint_of_subset_left qA st.prefixOffA.symm)
    (Finset.disjoint_of_subset_left qA st.offA.symm)
  have cap := bound _ _ bigger
  rw [three_order pack, st.order, qlen] at cap
  omega

/-- At maximum support, any exterior target of any representation of the support
belongs to the surviving witness prefix. -/
theorem State.exterior {L : Finset (Finset α)} {A S F : Finset α} {B N k : ℕ}
    {t y : List α} {s v : α} (st : State arc L A S B t s F y)
    (maximal : ∀ F' y', State arc L A S B t s F' y' → F'.card ≤ F.card)
    (stretch : ∀ u ∈ A, ∃ q, IsPath arc q ∧ q.head? = some u ∧ q.length = k ∧ q.toFinset ⊆ A)
    (bound : PackingBound arc N L) (large : N < B+k)
    (ht : IsPath arc t) (te : Enters arc t s) (tl : k ≤ t.length)
    (caseT : t.toFinset ⊆ A ∨
      ∀ q G, IsPacking arc L q G → PackingOff A q G → packingOrder q G ≤ B)
    {p D} (pack : IsPacking arc L p D) (start : p.head? = some s) (eqF : support p D = F)
    (ve : Enters arc p v) (vF : v ∉ F) : v ∈ y := by
  classical
  by_contra vy
  have vA := st.no_entry_A stretch bound large pack start eqF ve
  have vt : v ∉ t := by
    intro vt
    rcases caseT with sub | offbound
    · exact vA (sub (List.mem_toFinset.mpr vt))
    · subst F
      have bigger := three_paths pack start st.path st.enters st.prefixOffF
        (by simp [IsPath] : IsPath arc [v]) rfl ve (by simpa using vy) (by simpa using vF)
      have biggerOff : PackingOff A ((y ++ p) ++ [v]) D := by
        rw [← disjoint_support, append_support, prepend_support]
        exact Finset.disjoint_union_left.mpr ⟨by simpa using vA,
          Finset.disjoint_union_left.mpr ⟨st.prefixOffA, st.offA⟩⟩
      have cap := offbound _ _ bigger biggerOff
      rw [three_order pack, st.order] at cap
      simp only [List.length_singleton] at cap
      omega
  have bigger := st.extend ht te tl bound large pack start eqF ve vA vF vy vt
  have le := maximal _ _ bigger
  rw [Finset.card_insert_of_notMem vF] at le
  omega

/-- Returning to a suffix of the surviving prefix is subject to the remaining
capacity after the incoming path and the fixed support have been used. -/
theorem State.suffix_bound {L : Finset (Finset α)} {A S F : Finset α} {B N k : ℕ}
    {t a b : List α} {s v : α} (st : State arc L A S B t s F (a ++ v :: b))
    (bound : PackingBound arc N L) (ht : IsPath arc t) (te : Enters arc t s) (tl : k ≤ t.length)
    {p D} (pack : IsPacking arc L p D) (start : p.head? = some s) (eqF : support p D = F)
    (ve : Enters arc p v) : (v :: b).length ≤ N - k - F.card := by
  subst F
  have sub : (v :: b).toFinset ⊆ (a ++ v :: b).toFinset := by
    rw [List.toFinset_append]; exact Finset.subset_union_right
  have hq : IsPath arc (v :: b) :=
    ⟨by simp, (List.nodup_append.mp st.path.2.1).2.1, st.path.2.2.right_of_append⟩
  have bigger := three_paths pack start ht te st.incomingOff hq rfl ve
    (Finset.disjoint_of_subset_left sub st.prefixOffT)
    (Finset.disjoint_of_subset_left sub st.prefixOffF)
  have cap := bound _ _ bigger
  rw [three_order pack] at cap
  omega

/-- If the cycle through a suffix of the prefix were admitted, keeping the
unused prefix as a witness would strictly enlarge the original eligible union. -/
theorem State.forbidden_closure {L : Finset (Finset α)} {A S F : Finset α} {B N k : ℕ}
    {t a b : List α} {s v : α} (st : State arc L A S B t s F (a ++ v :: b))
    (maximal : MaxEligible arc L A B S) (large : N < B+k)
    (bound : PackingBound arc N L) (ht : IsPath arc t) (te : Enters arc t s) (tl : k ≤ t.length)
    {p D} (pack : IsPacking arc L p D) (start : p.head? = some s) (eqF : support p D = F)
    (ve : Enters arc p v) : (v :: b).toFinset ∪ p.toFinset ∉ L := by
  classical
  intro admitted
  let H := (v :: b).toFinset
  let C := H ∪ p.toFinset
  have split := List.nodup_append.mp st.path.2.1
  have preH : Disjoint a.toFinset H := split_nodup st.path.2.1
  have aF := st.prefixOffF
  have aA := st.prefixOffA
  rw [List.toFinset_append, Finset.disjoint_union_left] at aF aA
  have dr : Disjoint p.toFinset (D.biUnion id) :=
    (Finset.disjoint_biUnion_right ..).mpr pack.path_disjoint
  have Hlen : H.card = (v :: b).length := List.toFinset_card_of_nodup split.2.1
  have ae : a ≠ [] := by
    have sz := st.suffix_bound bound ht te tl pack start eqF ve
    have cap := st.packed.cap bound ht te st.incomingOff
    have total := st.order
    simp only [List.length_append] at total
    intro emp
    rw [emp] at total
    simp only [List.length_nil, Nat.zero_add] at total
    omega
  have aPath : IsPath arc a := ⟨ae, split.1, st.path.2.2.left_of_append⟩
  have Fparts : p.toFinset ∪ D.biUnion id = F := eqF
  have aParts := aF.1
  have HParts := aF.2
  rw [← Fparts, Finset.disjoint_union_right] at aParts HParts
  have Cparts : Disjoint C (D.biUnion id) := Finset.disjoint_union_left.mpr ⟨HParts.2, dr⟩
  have newpack : IsPacking arc L a (insert C D) := by
    refine ⟨aPath, Finset.insert_subset admitted pack.admitted, ?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hd
      · exact Finset.disjoint_union_right.mpr ⟨preH, aParts.1⟩
      · exact (Finset.disjoint_biUnion_right ..).mp aParts.2 J hd
    · intro I hi J hj ne
      rcases Finset.mem_insert.mp hi with rfl | hi <;> rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (ne rfl).elim
      · exact (Finset.disjoint_biUnion_right ..).mp Cparts J hj
      · exact ((Finset.disjoint_biUnion_right ..).mp Cparts I hi).symm
      · exact pack.pieces_disjoint I hi J hj ne
  have unionEq : (insert C D).biUnion id = H ∪ F := by
    rw [Finset.biUnion_insert, ← Fparts]
    change (H ∪ p.toFinset) ∪ _ = H ∪ (p.toFinset ∪ _)
    exact Finset.union_assoc ..
  have full : support a (insert C D) = a.toFinset ∪ (H ∪ F) := by simp only [support, unionEq]
  have hOff : PackingOff A a (insert C D) := by
    rw [← disjoint_support, full, Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨aA.1, aA.2, st.offA⟩
  have hOrder : packingOrder a (insert C D) = B := by
    rw [newpack.order_eq_card, unionEq, Finset.card_union_of_disjoint
      (Finset.disjoint_union_right.mpr ⟨preH, aF.1⟩), Finset.card_union_of_disjoint aF.2,
      List.toFinset_card_of_nodup split.1, Hlen]
    have total := st.order
    simp only [List.length_append] at total
    omega
  have elig : Eligible arc L A B (H ∪ F) := ⟨a, insert C D, newpack, hOff, unionEq, hOrder⟩
  have eqS := maximal.2 _ elig (st.covered.trans Finset.subset_union_right)
  have vh : v ∈ H := by simp [H]
  have vS : v ∈ S := eqS ▸ Finset.mem_union_left F vh
  exact Finset.disjoint_left.mp aF.2 vh (st.covered vS)

/-- An exterior return closes a forbidden cycle in the concatenation of the
packing path and the returned-to suffix, so their combined order is at most k. -/
theorem State.exterior_suffix_size {L : Finset (Finset α)} {A S F : Finset α} {B N k : ℕ}
    {t a b : List α} {s v : α} (st : State arc L A S B t s F (a ++ v :: b))
    (oriented : IsOriented arc) (longer : ∀ C, IsCycleSupport arc C → k < C.card → C ∈ L)
    (maximal : MaxEligible arc L A B S) (large : N < B+k)
    (bound : PackingBound arc N L) (ht : IsPath arc t) (te : Enters arc t s) (tl : k ≤ t.length)
    {p D} (pack : IsPacking arc L p D) (start : p.head? = some s) (eqF : support p D = F)
    (ve : Enters arc p v) : (v :: b).length + p.length ≤ k := by
  have Hn : v :: b ≠ [] := by simp
  have hp : IsPath arc (v :: b) := ⟨Hn, (List.nodup_append.mp st.path.2.1).2.1,
    st.path.2.2.right_of_append⟩
  have sep := st.prefixOffF
  rw [List.toFinset_append, Finset.disjoint_union_left, ← eqF] at sep
  have hsep := (Finset.disjoint_union_right.mp sep.2).1.symm
  have closedPath := join_path pack.path hp hsep ve rfl
  obtain ⟨u, hu, edge⟩ := st.enters
  rw [same_end _ Hn, List.getLast?_eq_some_getLast Hn, Option.some.injEq] at hu
  have head := start
  rw [List.head?_eq_some_head pack.path.1, Option.some.injEq] at head
  have closed := cycleSupport_of_closing oriented closedPath (by
    rw [List.getLast_append_of_ne_nil _ Hn, List.head_append_of_ne_nil pack.path.1, head, hu]
    exact edge)
  have forbidden := st.forbidden_closure maximal large bound ht te tl pack start eqF ve
  by_contra! small
  have len : k < (p ++ v :: b).toFinset.card := by
    rw [List.toFinset_card_of_nodup closedPath.2.1, List.length_append]
    omega
  have allow := longer _ closed len
  rw [List.toFinset_append, Finset.union_comm] at allow
  exact forbidden allow

end Thomasse.Marked
