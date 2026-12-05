import Thomasse.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

/-- A vertex set carrying a simple directed cycle. Rotations have the same support. -/
def IsCycleSupport (arc : α → α → Prop) (C : Finset α) : Prop :=
  3 ≤ C.card ∧ ∃ (p : List α) (hp : IsPath arc p),
    p.toFinset = C ∧ arc (p.getLast hp.1) (p.head hp.1)

/-- One path and a family of disjoint residual pieces from the admitted family. -/
structure IsPacking (arc : α → α → Prop) (allowed : Finset (Finset α))
    (p : List α) (D : Finset (Finset α)) : Prop where
  path : IsPath arc p
  admitted : D ⊆ allowed
  path_disjoint : ∀ C ∈ D, Disjoint p.toFinset C
  pieces_disjoint : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C'

def packingOrder (p : List α) (D : Finset (Finset α)) : ℕ :=
  p.length + ∑ C ∈ D, C.card

def PackingOff (K : Finset α) (p : List α) (D : Finset (Finset α)) : Prop :=
  Disjoint p.toFinset K ∧ ∀ C ∈ D, Disjoint C K

def PackingBound (arc : α → α → Prop) (N : ℕ) (allowed : Finset (Finset α)) : Prop :=
  ∀ p D, IsPacking arc allowed p D → packingOrder p D ≤ N

/-- Erasing the first successful piece leaves a packing on its complement. -/
theorem remove_critical_piece {N : ℕ} {A : Finset (Finset α)} {K : Finset α}
    (bound : PackingBound arc N A) {p : List α} {D : Finset (Finset α)}
    (h : IsPacking arc (insert K A) p D) (large : N < packingOrder p D) :
    K ∈ D ∧ IsPacking arc A p (D.erase K) ∧ PackingOff K p (D.erase K) ∧
      packingOrder p (D.erase K) + K.card = packingOrder p D ∧
      N - K.card < packingOrder p (D.erase K) := by
  have used : K ∈ D := by
    by_contra hn
    have old : D ⊆ A := by
      intro C hC
      rcases Finset.mem_insert.mp (h.admitted hC) with rfl | hA
      · exact (hn hC).elim
      · exact hA
    exact (Nat.not_lt_of_ge (bound p D {h with admitted := old})) large
  have hadm : D.erase K ⊆ A := by
    intro C hC
    exact (Finset.mem_insert.mp (h.admitted (Finset.mem_erase.mp hC).2)).resolve_left
      (Finset.mem_erase.mp hC).1
  have residual : IsPacking arc A p (D.erase K) :=
    ⟨h.path, hadm, fun C hC => h.path_disjoint C (Finset.mem_erase.mp hC).2,
     fun C hC C' hC' => h.pieces_disjoint C (Finset.mem_erase.mp hC).2 C'
       (Finset.mem_erase.mp hC').2⟩
  have order : packingOrder p (D.erase K) + K.card = packingOrder p D := by
    unfold packingOrder
    rw [Nat.add_assoc, D.sum_erase_add Finset.card used]
  have pos : 0 < packingOrder p (D.erase K) := by
    have hp := List.length_pos_iff.mpr h.path.1
    unfold packingOrder
    omega
  refine ⟨used, residual, ⟨h.path_disjoint K used, ?_⟩, order, by omega⟩
  intro C hC
  exact h.pieces_disjoint C (Finset.mem_erase.mp hC).2 K used (Finset.mem_erase.mp hC).1

/-- The data just before the critical admission. The specified outside vertex is
the unique artificial piece considered by the construction. -/
structure CriticalAdmission (arc : α → α → Prop) (N : ℕ) (outside : α)
    (K : Finset α) (allowed : Finset (Finset α)) : Prop where
  critical : IsCycleSupport arc K ∨ K = {outside}
  fresh : K ∉ allowed
  genuine : ∀ C ∈ allowed, IsCycleSupport arc C
  preceding : ∀ C ∈ allowed, K.card ≤ C.card
  longer : ∀ C, IsCycleSupport arc C → K.card < C.card → C ∈ allowed
  bound : PackingBound arc N allowed
  witness : ∃ p D, IsPacking arc allowed p D ∧ PackingOff K p D ∧
    N - K.card < packingOrder p D ∧ N < packingOrder p D + K.card

/-- The upper-closed, bounded subfamilies are precisely possible initial segments
for some tie order. Maximizing their cardinality locates a first successful admission. -/
theorem exists_criticalAdmission [Fintype α] (p₀ : List α) (h₀ : IsPath arc p₀)
    (longest : ∀ p, IsPath arc p → p.length ≤ p₀.length)
    (outside : α) (hoff : outside ∉ p₀) :
    ∃ K A, CriticalAdmission arc p₀.length outside K A := by
  classical
  let cycles := (Finset.univ : Finset α).powerset.filter (IsCycleSupport arc)
  have mem_cycles (C : Finset α) : C ∈ cycles ↔ IsCycleSupport arc C := by simp [cycles]
  let upper (A : Finset (Finset α)) :=
    ∀ C ∈ A, ∀ B ∈ cycles, C.card < B.card → B ∈ A
  let families := cycles.powerset.filter fun A => PackingBound arc p₀.length A ∧ upper A
  have empty_bound : PackingBound arc p₀.length ∅ := by
    intro p D h
    have de : D = ∅ := Finset.subset_empty.mp h.admitted
    simpa [de, packingOrder] using longest p h.path
  have empty_mem : ∅ ∈ families := by simp [families, empty_bound, upper]
  obtain ⟨A, hA, hmax⟩ := families.exists_max_image Finset.card ⟨_, empty_mem⟩
  obtain ⟨hsub, bound, hup⟩ :
      A ⊆ cycles ∧ PackingBound arc p₀.length A ∧ upper A := by simpa [families] using hA
  have gen : ∀ C ∈ A, IsCycleSupport arc C := fun C hC => (mem_cycles C).mp (hsub hC)
  by_cases done : cycles ⊆ A
  · have off : Disjoint p₀.toFinset {outside} := by simpa using hoff
    refine ⟨{outside}, A, Or.inr rfl, ?_, gen, ?_, ?_, bound, ?_⟩
    · intro h
      have := (gen _ h).1
      simp at this
    · intro C hc
      have := (gen C hc).1
      rw [Finset.card_singleton]
      omega
    · exact fun C hC _ => done ((mem_cycles C).mpr hC)
    · have pack : IsPacking arc A p₀ ∅ := ⟨h₀, by simp, by simp, by simp⟩
      refine ⟨p₀, ∅, pack, ⟨off, by simp⟩, ?_, ?_⟩
      · have := List.length_pos_iff.mpr h₀.1
        simp [packingOrder]
        omega
      · simp [packingOrder]
  · have nonempty : (cycles \ A).Nonempty := by
      by_contra! he
      apply done
      intro C hC
      by_contra hc
      exact (Finset.notMem_empty C) (he ▸ Finset.mem_sdiff.mpr ⟨hC, hc⟩)
    obtain ⟨K, hdiff, biggest⟩ := (cycles \ A).exists_max_image Finset.card nonempty
    obtain ⟨hK, fresh⟩ := Finset.mem_sdiff.mp hdiff
    have longer : ∀ C ∈ cycles, K.card < C.card → C ∈ A := by
      intro C hC hlt
      by_contra hn
      exact (Nat.not_lt_of_ge (biggest C (Finset.mem_sdiff.mpr ⟨hC, hn⟩))) hlt
    have next_upper : upper (insert K A) := by
      intro C hc B hb hlt
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp hc with rfl | ha
      · exact longer B hb hlt
      · exact hup C ha B hb hlt
    have next_fails : ¬ PackingBound arc p₀.length (insert K A) := by
      intro hn
      have hi : insert K A ∈ families :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK hsub),
          hn, next_upper⟩
      have le := hmax _ hi
      rw [Finset.card_insert_of_notMem fresh] at le
      omega
    unfold PackingBound at next_fails
    push Not at next_fails
    obtain ⟨p, D, pack, large⟩ := next_fails
    obtain ⟨_, residual, off, order, enough⟩ := remove_critical_piece bound pack large
    refine ⟨K, A, Or.inl ((mem_cycles K).mp hK), fresh, gen, ?_, ?_, bound,
      p, D.erase K, residual, off, enough, by omega⟩
    · intro C hC
      by_contra! small
      exact fresh (hup C hC K hK small)
    · exact fun C hC => longer C ((mem_cycles C).mpr hC)

/-- Opening a genuine cycle at a prescribed vertex produces a path with that
start, traversing precisely the support. -/
theorem IsCycleSupport.open_at {C : Finset α} (cycle : IsCycleSupport arc C)
    {s : α} (hs : s ∈ C) :
    ∃ (p : List α) (hp : IsPath arc p), p.head hp.1 = s ∧ p.toFinset = C ∧
      arc (p.getLast hp.1) s := by
  obtain ⟨_, l, hl, rfl, closing⟩ := cycle
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hs)
  have hb : s :: b ≠ [] := by simp
  have chain : ((s :: b) ++ a).IsChain arc := by
    apply hl.2.2.right_of_append.append hl.2.2.left_of_append
    intro x hx y hy
    cases a with
    | nil => simp at hy
    | cons t rest =>
      rw [List.getLast?_eq_some_getLast hb] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      simp only [Option.mem_some_iff] at hx
      subst x
      subst y
      rw [List.getLast_append_of_ne_nil (l := t :: rest) _ hb] at closing
      exact closing
  have path : IsPath arc ((s :: b) ++ a) :=
    ⟨by simp, List.perm_append_comm.nodup hl.2.1, chain⟩
  refine ⟨_, path, rfl, by simp only [List.toFinset_append, Finset.union_comm], ?_⟩
  cases a with
  | nil => simpa using closing
  | cons t rest =>
    have join := (List.isChain_append.mp hl.2.2).2.2
    have ha : t :: rest ≠ [] := by simp
    rw [List.getLast_append_of_ne_nil _ ha]
    apply join
    · simp [List.getLast?_eq_some_getLast ha]
    · simp

theorem IsCycleSupport.end_at {C : Finset α} (cycle : IsCycleSupport arc C)
    {s : α} (hs : s ∈ C) :
    ∃ (p : List α) (hp : IsPath arc p), p.getLast? = some s ∧ p.toFinset = C ∧
      arc s (p.head hp.1) := by
  obtain ⟨l, hl, head, support, closing⟩ := cycle.open_at hs
  cases l with
  | nil => exact (hl.1 rfl).elim
  | cons u tail =>
    change u = s at head
    subst u
    cases tail with
    | nil =>
      have := cycle.1
      rw [← support] at this
      simp at this
    | cons v t =>
      have ht : v :: t ≠ [] := by simp
      have hchain := hl.2.2
      rw [List.isChain_cons_cons] at hchain
      have appended : ((v :: t) ++ [s]).IsChain arc := by
        apply hchain.2.append (by simp)
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast ht] at hx
        simp only [Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst x
        subst y
        simpa only [List.getLast_cons ht] using closing
      have hh : IsPath arc ((v :: t) ++ [s]) :=
        ⟨by simp, (List.perm_append_comm (l₁ := [s]) (l₂ := v :: t)).nodup hl.2.1, appended⟩
      refine ⟨_, hh, ?_, ?_, hchain.1⟩
      · rw [List.getLast?_eq_some_getLast hh.1, List.getLast_append_of_ne_nil _ (by simp : [s] ≠ [])]
        rfl
      · rw [← support, List.toFinset_append]
        simp [Finset.insert_comm]

theorem CriticalAdmission.open_at {N : ℕ} {outside s : α} {K A}
    (h : CriticalAdmission arc N outside K A) (hs : s ∈ K) :
    ∃ (p : List α) (hp : IsPath arc p), p.head hp.1 = s ∧ p.toFinset = K := by
  rcases h.critical with cycle | rfl
  · obtain ⟨p, hp, head, support, _⟩ := cycle.open_at hs
    exact ⟨p, hp, head, support⟩
  · obtain rfl := Finset.mem_singleton.mp hs
    exact ⟨[s], by simp [IsPath], rfl, by simp⟩

omit [DecidableEq α] in
/-- Bounded graphs contain a longest path, obtained by maximizing a realized order. -/
theorem exists_longestPath_of_bound [Nonempty α] (M : ℕ)
    (bound : ∀ p, IsPath arc p → p.length ≤ M) :
    ∃ (p : List α), IsPath arc p ∧ ∀ t, IsPath arc t → t.length ≤ p.length := by
  classical
  let orders := (Finset.range (M + 1)).filter fun n => ∃ p, IsPath arc p ∧ p.length = n
  have realize (p) (hp : IsPath arc p) : p.length ∈ orders :=
    Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr (bound p hp), p, hp, rfl⟩
  obtain ⟨v⟩ := ‹Nonempty α›
  have hn : orders.Nonempty := ⟨_, realize [v] (by simp [IsPath])⟩
  obtain ⟨p, hp, len⟩ := (Finset.mem_filter.mp (orders.max'_mem hn)).2
  exact ⟨p, hp, fun t ht => len ▸ orders.le_max' _ (realize t ht)⟩

theorem IsPacking.order_eq_card {A p D} (h : IsPacking arc A p D) :
    packingOrder p D = (p.toFinset ∪ D.biUnion id).card := by
  have hd : Disjoint p.toFinset (D.biUnion id) :=
    (Finset.disjoint_biUnion_right ..).mpr h.path_disjoint
  rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup h.path.2.1,
      Finset.card_biUnion (t := id) (fun _ hc _ hb ne => h.pieces_disjoint _ hc _ hb ne)]
  rfl

/-- Among maximum packings off the critical support, maximize the number of
vertices covered by cycles. -/
theorem CriticalAdmission.max_off {N : ℕ} {outside : α} {K A}
    (h : CriticalAdmission arc N outside K A) :
    ∃ p D, IsPacking arc A p D ∧ PackingOff K p D ∧
      N - K.card < packingOrder p D ∧
      (∀ t T, IsPacking arc A t T → PackingOff K t T → packingOrder t T ≤ packingOrder p D) ∧
      (∀ t T, IsPacking arc A t T → PackingOff K t T → packingOrder t T = packingOrder p D →
        (T.biUnion id).card ≤ (D.biUnion id).card) := by
  classical
  obtain ⟨q, Q, pack, off, enough, _⟩ := h.witness
  let orders := (Finset.range (N+1)).filter fun n =>
    ∃ p D, IsPacking arc A p D ∧ PackingOff K p D ∧ packingOrder p D = n
  have mem_order {p D} (good : IsPacking arc A p D) (away : PackingOff K p D) :
      packingOrder p D ∈ orders := Finset.mem_filter.mpr
    ⟨Finset.mem_range_succ_iff.mpr (h.bound p D good), p, D, good, away, rfl⟩
  let B := orders.max' ⟨_, mem_order pack off⟩
  obtain ⟨r, R, rp, ro, rB⟩ := (Finset.mem_filter.mp (orders.max'_mem _)).2
  let sizes := (Finset.range (B+1)).filter fun n =>
    ∃ p D, IsPacking arc A p D ∧ PackingOff K p D ∧ packingOrder p D = B ∧
      (D.biUnion id).card = n
  have mem_size {p D} (good : IsPacking arc A p D) (away : PackingOff K p D)
      (eqB : packingOrder p D = B) : (D.biUnion id).card ∈ sizes := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr ?_, p, D, good, away, eqB, rfl⟩
    rw [← eqB, good.order_eq_card]
    exact Finset.card_le_card Finset.subset_union_right
  obtain ⟨p, D, pp, po, pB, psize⟩ :=
    (Finset.mem_filter.mp (sizes.max'_mem ⟨_, mem_size rp ro rB⟩)).2
  refine ⟨p, D, pp, po, ?_, ?_, ?_⟩
  · rw [pB]
    exact enough.trans_le (orders.le_max' _ (mem_order pack off))
  · intro t T tp toff
    rw [pB]
    exact orders.le_max' _ (mem_order tp toff)
  · intro t T tp toff tB
    rw [psize]
    exact sizes.le_max' _ (mem_size tp toff (tB.trans pB))

end Thomasse
