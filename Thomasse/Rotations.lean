import Thomasse.Tournament
import Thomasse.Admission
import Thomasse.RotationSuffix
import Mathlib.GroupTheory.Perm.List
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Thomasse
namespace Rotation

variable {α : Type*}

/-- On a fixed support, close the path by one artificial link from its end to its
start. Every other link, including those of all residual cycles, is an arc. -/
structure Cover (arc : α → α → Prop) (start : α) where
  succ : Equiv.Perm α
  last : α
  closes : succ last = start
  follows : ∀ x, x ≠ last → arc x (succ x)

variable {arc : α → α → Prop} {start : α}

/-- An arc from the end to a target replaces the predecessor of that target
as the site of the artificial link. This permits either cutting or joining. -/
noncomputable def turn (p : Cover arc start) (target : α) (h : arc p.last target) :
    Cover arc start := by
  classical
  let u := p.succ.symm target
  refine ⟨(Equiv.swap p.last u).trans p.succ, u, ?_, ?_⟩
  · simp [p.closes]
  · intro x hx
    by_cases he : x = p.last
    · subst x
      simpa [u] using h
    · simpa [Equiv.swap_apply_of_ne_of_ne he hx] using p.follows x he

/-- A move is available only if its resulting residual cycles are admitted.
The predicate can in particular test the actual cycles of the new permutation. -/
inductive Reach (admitted : Cover arc start → Prop) (initial : Cover arc start) :
    Cover arc start → Prop where
  | initial : Reach admitted initial initial
  | turn {p : Cover arc start} (prev : Reach admitted initial p)
      (t : α) (h : arc p.last t) (ok : admitted (turn p t h)) :
      Reach admitted initial (turn p t h)

noncomputable def ends [Fintype α] (admitted : Cover arc start → Prop)
    (initial : Cover arc start) : Finset α := by
  classical
  exact Finset.univ.filter fun v => ∃ p, Reach admitted initial p ∧ p.last = v

theorem end_mem [Fintype α] {admitted : Cover arc start → Prop} {initial p : Cover arc start}
    (h : Reach admitted initial p) : p.last ∈ ends admitted initial := by
  classical
  simpa [ends] using (show ∃ q, Reach admitted initial q ∧ q.last = p.last from ⟨p, h, rfl⟩)

private theorem image_swap [DecidableEq α] (R : Finset α) (f : α → α)
    {x y : α} (hx : x ∈ R) (hy : y ∈ R) :
    R.image (fun a => f (Equiv.swap x y a)) = R.image f := by
  have closed (a : α) (ha : a ∈ R) : Equiv.swap x y a ∈ R := by
    by_cases he : a = x
    · simpa [he] using hy
    by_cases he' : a = y
    · simpa [he'] using hx
    simpa [Equiv.swap_apply_of_ne_of_ne he he'] using ha
  ext b
  constructor
  · rintro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_, closed a ha, rfl⟩
  · rintro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_, closed a ha, by simp⟩

/-- The successor set of all reachable ends is invariant along every finite
sequence of legal rotations, including sequences with repeated packings. -/
theorem invariant [Fintype α] [DecidableEq α] {admitted : Cover arc start → Prop}
    {initial p : Cover arc start} (h : Reach admitted initial p) :
    (ends admitted initial).image p.succ = (ends admitted initial).image initial.succ := by
  induction h with
  | initial => rfl
  | @turn p prev t h ok ih =>
    rw [← ih]
    have hr : p.succ.symm t ∈ ends admitted initial := end_mem (Reach.turn prev t h ok)
    convert image_swap _ (⇑p.succ) (end_mem prev) hr using 1
    apply Finset.image_congr
    intro a _
    simp only [turn, Equiv.trans_apply, Equiv.swap_apply_def]
    split_ifs <;> rfl

theorem successors_card [Fintype α] [DecidableEq α] (admitted : Cover arc start → Prop)
    (initial : Cover arc start) :
    ((ends admitted initial).image initial.succ).card = (ends admitted initial).card :=
  Finset.card_image_of_injective _ initial.succ.injective

theorem start_mem_successors [Fintype α] [DecidableEq α] (admitted : Cover arc start → Prop)
    (initial : Cover arc start) : start ∈ (ends admitted initial).image initial.succ :=
  Finset.mem_image.mpr ⟨initial.last, end_mem Reach.initial, initial.closes⟩

/-- If an interior target is outside the invariant successor set, the move
along that particular arc produces a configuration with an inadmissible cycle. -/
theorem forbidden_turn [Fintype α] [DecidableEq α] {admitted : Cover arc start → Prop}
    {initial p : Cover arc start} (hp : Reach admitted initial p) {t : α}
    (ht : t ∉ (ends admitted initial).image initial.succ) (harc : arc p.last t) :
    ¬admitted (turn p t harc) := by
  intro ok
  have hr : p.succ.symm t ∈ ends admitted initial := end_mem (Reach.turn hp t harc ok)
  apply ht
  rw [← invariant hp]
  exact Finset.mem_image.mpr ⟨_, hr, p.succ.apply_symm_apply t⟩

/-- First positions of adjacent target pairs along the concatenated path. -/
def adjacent (B : Finset ℕ) : Finset ℕ :=
  B.filter fun i => i + 1 ∈ B

/-- Targets and their shifted positions overlap precisely at the successors
of these first positions. -/
theorem adjacent_image (B : Finset ℕ) :
    (adjacent B).image Nat.succ = B ∩ B.image Nat.succ := by
  ext j
  simp only [Finset.mem_image, Finset.mem_inter, adjacent, Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hi'⟩, rfl⟩
    exact ⟨hi', i, hi, rfl⟩
  · rintro ⟨hj, i, hi, rfl⟩
    exact ⟨i, ⟨hi, hj⟩, rfl⟩

/-- A target at position i closes a suffix of L-i vertices. In an oriented
graph the forbidden suffixes have orders between three and k inclusive. -/
theorem position_count {B : Finset ℕ} {L k : ℕ} (hk : 1 ≤ k)
    (lengths : ∀ i ∈ B, i + 3 ≤ L ∧ L ≤ i + k) :
    2 * B.card ≤ k - 1 + (adjacent B).card := by
  have sub : B ∪ B.image Nat.succ ⊆ Finset.Ico (L-k) (L-1) := by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · have hh := lengths j h
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      have hh := lengths i hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have cu := Finset.card_le_card sub
  rw [Nat.card_Ico] at cu
  have h := Finset.card_union_add_card_inter B (B.image Nat.succ)
  rw [← adjacent_image, Finset.card_image_of_injective _ Nat.succ_injective,
    Finset.card_image_of_injective _ Nat.succ_injective] at h
  omega

/-- Count adjacent pairs in the prefix directly by the allowed length z of a
return. Count the other first positions by their distinct actual vertex labels. -/
theorem adjacent_count [DecidableEq α] {B : Finset ℕ} {y z : ℕ}
    {labels : ℕ → α} {room : Finset α}
    (prefixShort : ∀ i ∈ B, i < y → y ≤ i + z)
    (inside : ∀ i ∈ adjacent B, y ≤ i → labels i ∈ room)
    (distinct : ∀ i ∈ B, ∀ j ∈ B, labels i = labels j → i = j) :
    (adjacent B).card ≤ z + room.card := by
  let pairs := adjacent B
  let before := pairs.filter fun i => i < y
  have left : before ⊆ Finset.Ico (y-z) y := by
    intro i hi
    obtain ⟨hi, hiy⟩ := Finset.mem_filter.mp hi
    have := prefixShort i (Finset.mem_filter.mp hi).1 hiy
    exact Finset.mem_Ico.mpr ⟨by omega, hiy⟩
  have right : (pairs \ before).card ≤ room.card := by
    apply Finset.card_le_card_of_injOn labels
    · intro i hi
      obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hi
      apply inside i h
      exact Nat.le_of_not_gt fun hlt => hn (Finset.mem_filter.mpr ⟨h, hlt⟩)
    · intro i hi j hj he
      exact distinct i (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1 j
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1 he
  have part := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (· < y) pairs)
  have count := Finset.card_le_card left
  rw [Nat.card_Ico] at count
  change (pairs \ before).card + before.card = pairs.card at part
  change pairs.card ≤ _
  omega

/-- Actual successor links determine the room available to first labels of
overlaps on the support. Excluding a specified unusable vertex is possible
by choosing the smaller room in adjacent_count. -/
theorem overlap_bound [DecidableEq α] {F R Q : Finset α} {σ : Equiv.Perm α}
    {B : Finset ℕ} {L k y z : ℕ} {labels : ℕ → α} (hk : 1 ≤ k)
    (succImage : R.image σ = Q)
    (lengths : ∀ i ∈ B, i + 3 ≤ L ∧ L ≤ i + k)
    (prefixShort : ∀ i ∈ B, i < y → y ≤ i + z)
    (outsideQ : ∀ i ∈ B, labels i ∉ Q)
    (interior : ∀ i ∈ B, y ≤ i → labels i ∈ F ∧ σ (labels i) = labels (i+1))
    (distinct : ∀ i ∈ B, ∀ j ∈ B, labels i = labels j → i = j) :
    2 * B.card ≤ k - 1 + (F \ (R ∪ Q)).card + z := by
  have h := adjacent_count prefixShort (room := F \ (R ∪ Q)) (labels := labels) (by
    intro i hi hy
    obtain ⟨hb, hnext⟩ := Finset.mem_filter.mp hi
    obtain ⟨hf, hs⟩ := interior i hb hy
    refine Finset.mem_sdiff.mpr ⟨hf, ?_⟩
    intro hbad
    rcases Finset.mem_union.mp hbad with hr | hq
    · apply outsideQ (i+1) hnext
      rw [← succImage, ← hs]
      exact Finset.mem_image_of_mem _ hr
    · exact outsideQ i hb hq) distinct
  have hp := position_count hk lengths
  omega

/-- A terminal concatenation of the remaining witness prefix with a rotated
packing path. The last two fields give the upper lengths of forbidden suffixes
and returns into the prefix. -/
structure TerminalPath (arc : α → α → Prop) (F R Q : Finset α) (k z : ℕ) (v : α) where
  body : List α
  path : IsPath arc body
  endpoint : body.getLast path.1 = v
  cut : ℕ
  cut_lt : cut < body.length
  start_mem : body[cut] ∈ Q
  onSupport : ∀ i (hi : i < body.length), cut ≤ i → body[i] ∈ F
  next_mem : ∀ i (hi : i+1 < body.length), cut ≤ i → body[i] ∈ R → body[i+1] ∈ Q
  covers : ∀ t, arc v t → t ∉ Q → t ∈ body
  suffixBound : ∀ i (hi : i < body.length), arc v body[i] → body[i] ∉ Q → body.length ≤ i+k
  returnBound : ∀ i (hi : i < body.length), i < cut → arc v body[i] → body[i] ∉ Q → cut ≤ i+z

variable {F R Q : Finset α} {k z : ℕ} {v : α}

private theorem terminal_last (t : TerminalPath arc F R Q k z v) :
    t.body.getD (t.body.length-1) v = v := by
  have hp := List.length_pos_iff.mpr t.path.1
  rw [← List.getElem_eq_getD (h := by omega), List.getElem_length_sub_one_eq_getLast, t.endpoint]

private theorem terminal_next (t : TerminalPath arc F R Q k z v) (i : ℕ)
    (h : i+1 < t.body.length) :
    arc (t.body.getD i v) (t.body.getD (i+1) v) := by
  rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := h)]
  exact List.isChain_iff_getElem.mp t.path.2.2 i h

/-- When the end lies outside Q, its predecessor on the packed path is outside
R and cannot be an outneighbor of the end. -/
theorem penultimate (ho : IsOriented arc) (t : TerminalPath arc F R Q k z v) (hv : v ∉ Q) :
    ∃ u ∈ F, u ∉ R ∧ ¬arc v u := by
  have hc := t.cut_lt
  have he : t.cut ≠ t.body.length-1 := by
    intro eq
    apply hv
    have hs := t.start_mem
    rw [List.getElem_eq_getD v, eq, terminal_last] at hs
    exact hs
  let i := t.body.length-2
  have hi : i+1 < t.body.length := by dsimp [i]; omega
  have hcut : t.cut ≤ i := by dsimp [i]; omega
  have hlast : i+1 = t.body.length-1 := by dsimp [i]; omega
  have hu := terminal_next t i hi
  rw [hlast, terminal_last] at hu
  refine ⟨_, t.onSupport i (by omega) hcut, ?_, ?_⟩
  · intro hr
    have hn := t.next_mem i hi hcut hr
    rw [List.getElem_eq_getD v, hlast, terminal_last] at hn
    exact hv hn
  · rw [List.getElem_eq_getD v]
    exact ho hu

/-- Count the outgoing arcs of one reached end. The room on F is restricted
to its actual outneighbors. This records the improvement from an unusable
penultimate vertex in the disjoint case. -/
theorem terminal_degree [DecidableEq α] [DecidableRel arc] {d : ℕ}
    (ho : IsOriented arc) (hd : MinOut arc d) (hk : 1 ≤ k)
    (t : TerminalPath arc F R Q k z v) :
    2*d ≤ 2*(Q.filter (arc v)).card + (k-1) + ((F \ (R ∪ Q)).filter (arc v)).card + z := by
  let lab (i : ℕ) := t.body.getD i v
  let B := (Finset.range t.body.length).filter fun i => arc v (lab i) ∧ lab i ∉ Q
  have memB (i : ℕ) : i ∈ B ↔ i < t.body.length ∧ arc v (lab i) ∧ lab i ∉ Q := by
    simp [B]
  have getlab (i : ℕ) (hi : i < t.body.length) : t.body[i] = lab i := List.getElem_eq_getD v
  have bounds (i : ℕ) (hb : i ∈ B) : i+3 ≤ t.body.length ∧ t.body.length ≤ i+k := by
    obtain ⟨hi, ha, hq⟩ := (memB i).mp hb
    constructor
    · have ne : i ≠ t.body.length-1 := by
        intro he
        rw [he] at ha
        change arc v (t.body.getD (t.body.length-1) v) at ha
        rw [terminal_last] at ha
        exact ho ha ha
      have ne' : i+1 ≠ t.body.length-1 := by
        intro he
        have hn := terminal_next t i (by omega)
        rw [he, terminal_last] at hn
        exact ho ha hn
      omega
    · apply t.suffixBound i hi
      · rwa [getlab]
      · rwa [getlab]
  have pos := position_count hk bounds
  have overlap := adjacent_count (B := B) (y := t.cut) (z := z) (labels := lab)
    (room := (F \ (R ∪ Q)).filter (arc v)) (by
      intro i hb hy
      obtain ⟨hi, ha, hq⟩ := (memB i).mp hb
      exact t.returnBound i hi hy (by rwa [getlab]) (by rwa [getlab])) (by
      intro i hpair hy
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hi, ha, hq⟩ := (memB i).mp h
      obtain ⟨hi', _, hq'⟩ := (memB (i+1)).mp h'
      have hf := t.onSupport i hi hy
      rw [getlab] at hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hf, ?_⟩, ha⟩
      intro hun
      rcases Finset.mem_union.mp hun with hr | hh
      · apply hq'
        rw [← getlab (i+1) hi']
        exact t.next_mem i hi' hy (by rwa [getlab])
      · exact hq hh) (by
      intro i hi j hj he
      exact (List.Nodup.getD_inj ((memB i).mp hi).1 ((memB j).mp hj).1 t.path.2.1).mp he)
  obtain ⟨targets, size, arcs⟩ := hd v
  have sub : targets ⊆ Q.filter (arc v) ∪ B.image lab := by
    intro x hx
    have ha := arcs x hx
    by_cases hq : x ∈ Q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, ha⟩)
    · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (t.covers x ha hq)
      rw [getlab] at he
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, (memB i).mpr ⟨hi, he ▸ ha, he ▸ hq⟩, he⟩)
  have lower := Finset.card_le_card sub
  have unionBound := Finset.card_union_le (Q.filter (arc v)) (B.image lab)
  have imageBound := Finset.card_image_le (s := B) (f := lab)
  omega

private theorem filter_short [DecidableEq α] {p : α → Prop} [DecidablePred p]
    {s : Finset α} {u : α} (hu : u ∈ s) (hno : ¬p u) : (s.filter p).card < s.card := by
  apply Finset.card_lt_card
  exact lt_of_le_of_ne (Finset.filter_subset _ _) (fun eq =>
    hno (Finset.mem_filter.mp (eq.symm ▸ hu : u ∈ s.filter p)).2)

/-- The terminal-support contradiction. The input for each reached end is a
path and its two suffix bounds. All overlap, averaging and penultimate savings
are derived from those paths and from arc asymmetry. -/
theorem no_terminal_family [DecidableEq α] [DecidableRel arc] {N d : ℕ}
    (ho : IsOriented arc) (hd : MinOut arc d) (hk : 1 ≤ k) (short : N ≤ 2*d+1)
    (order : k + F.card + z = N) (rF : R ⊆ F) (qF : Q ⊆ F)
    (neR : R.Nonempty) (eqCard : R.card = Q.card)
    (paths : ∀ v ∈ R, Nonempty (TerminalPath arc F R Q k z v)) : False := by
  let J := R ∩ Q
  let W := F \ (R ∪ Q)
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.union_subset rF qF)
  have both := Finset.card_union_add_card_inter R Q
  have size : F.card + J.card = 2*Q.card + W.card := by
    dsimp [J, W]
    omega
  by_cases hj : J.Nonempty
  · obtain ⟨v, hv, hdeg⟩ := exists_low_internal_outdegree ho J hj
    have hsub : J ⊆ Q := Finset.inter_subset_right
    have hsub' : J.filter (arc v) ⊆ Q.filter (arc v) := Finset.filter_subset_filter _ hsub
    have outer : Q.filter (arc v) \ J.filter (arc v) ⊆ Q \ J := by
      intro x hx
      obtain ⟨hq, hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_sdiff.mpr ⟨hm, fun hj' => hn (Finset.mem_filter.mpr ⟨hj', ha⟩)⟩
    have h₁ := Finset.card_le_card outer
    have h₂ := Finset.card_sdiff_add_card_eq_card hsub
    have h₃ := Finset.card_sdiff_add_card_eq_card hsub'
    obtain ⟨t⟩ := paths v (Finset.mem_inter.mp hv).1
    have h₄ := terminal_degree ho hd hk t
    have h₅ := Finset.card_le_card (Finset.filter_subset (arc v) W)
    change 2*d ≤ 2*(Q.filter (arc v)).card + (k-1) + (W.filter (arc v)).card + z at h₄
    omega
  · have hzero : J.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hj)
    obtain ⟨v, hv⟩ := neR
    have hvq : v ∉ Q := fun h => hj ⟨v, Finset.mem_inter.mpr ⟨hv,h⟩⟩
    obtain ⟨t⟩ := paths v hv
    obtain ⟨u, hu, hur, hno⟩ := penultimate ho t hvq
    have deg := terminal_degree ho hd hk t
    change 2*d ≤ 2*(Q.filter (arc v)).card + (k-1) + (W.filter (arc v)).card + z at deg
    by_cases huq : u ∈ Q
    · have h₁ := filter_short huq hno
      have h₂ := Finset.card_le_card (Finset.filter_subset (arc v) W)
      omega
    · have huw : u ∈ W := Finset.mem_sdiff.mpr ⟨hu, fun h =>
        (Finset.mem_union.mp h).elim hur huq⟩
      have h₁ := filter_short huw hno
      have h₂ := Finset.card_le_card (Finset.filter_subset (arc v) Q)
      omega

/-- A displayed list follows the permutation around one of its cycles. For
the distinguished path its last link is the artificial closing link. -/
def Reads (σ : Equiv.Perm α) (p : List α) (hp : p ≠ []) : Prop :=
  p.IsChain (fun a b => σ a = b) ∧ σ (p.getLast hp) = p.head hp

theorem reads_formPerm [DecidableEq α] {p : List α} (hp : p ≠ []) (hn : p.Nodup) :
    Reads p.formPerm p hp := by
  refine ⟨List.isChain_iff_getElem.mpr (p.formPerm_apply_lt_getElem hn), ?_⟩
  cases p with
  | nil => contradiction
  | cons a l => simp

private theorem chain_permutation_congr {f g : Equiv.Perm α} {p : List α}
    (hp : p ≠ []) (hn : p.Nodup)
    (he : ∀ a ∈ p, a ≠ p.getLast hp → f a = g a) :
    p.IsChain (fun a b => f a = b) ↔ p.IsChain (fun a b => g a = b) := by
  simp only [List.isChain_iff_getElem]
  have atPos (i : ℕ) (hi : i+1 < p.length) : f p[i] = g p[i] := by
    apply he _ (List.getElem_mem ..)
    intro heq
    rw [List.getLast_eq_getElem, hn.getElem_inj] at heq
    omega
  constructor <;> intro h i hi
  · rw [← atPos i hi]
    exact h i hi
  · rw [atPos i hi]
    exact h i hi

/-- Splitting a closed list into two closed lists, or joining the two lists,
changes exactly the successors of their last vertices. -/
theorem reads_join_iff [DecidableEq α] (σ : Equiv.Perm α) {p c : List α}
    (hp : p ≠ []) (hc : c ≠ []) (hn : (p ++ c).Nodup) :
    Reads ((Equiv.swap (p.getLast hp) (c.getLast hc)).trans σ) (p ++ c) (by simp [hp]) ↔
      Reads σ p hp ∧ Reads σ c hc := by
  let σ' := (Equiv.swap (p.getLast hp) (c.getLast hc)).trans σ
  obtain ⟨np, nc, dis⟩ := List.nodup_append'.mp hn
  have onP : p.IsChain (fun a b => σ' a = b) ↔ p.IsChain (fun a b => σ a = b) := by
    apply chain_permutation_congr hp np
    intro a ha hlast
    have hother : a ≠ c.getLast hc := fun he => dis ha (he ▸ List.getLast_mem hc)
    simp [σ', Equiv.swap_apply_of_ne_of_ne hlast hother]
  have onC : c.IsChain (fun a b => σ' a = b) ↔ c.IsChain (fun a b => σ a = b) := by
    apply chain_permutation_congr hc nc
    intro a ha hlast
    have hother : a ≠ p.getLast hp := fun he => dis (he ▸ List.getLast_mem hp) ha
    simp [σ', Equiv.swap_apply_of_ne_of_ne hother hlast]
  change Reads σ' _ _ ↔ _
  unfold Reads
  rw [List.isChain_append, onP, onC, List.getLast?_eq_some_getLast hp,
    List.head?_eq_some_head hc, List.getLast_append_of_ne_nil _ hc, List.head_append_of_ne_nil hp]
  simp [σ', and_assoc, and_comm, and_left_comm]

private theorem append_isPath {p c : List α} (pp : IsPath arc p) (cp : IsPath arc c)
    (hd : List.Disjoint p c) (link : arc (p.getLast pp.1) (c.head cp.1)) :
    IsPath arc (p ++ c) := by
  refine ⟨by simp [pp.1], List.nodup_append'.mpr ⟨pp.2.1, cp.2.1, hd⟩,
    pp.2.2.append cp.2.2 ?_⟩
  simpa [List.getLast?_eq_some_getLast pp.1, List.head?_eq_some_head cp.1] using link

/-- Open a residual cycle at the target and adjoin its traversal to the path.
The old and new packings have the same vertex set. -/
theorem join_packing [DecidableEq α] {A D : Finset (Finset α)} {p c : List α}
    (h : IsPacking arc A p D) (cp : IsPath arc c) (hc : c.toFinset ∈ D)
    (link : arc (p.getLast h.path.1) (c.head cp.1)) :
    IsPacking arc A (p ++ c) (D.erase c.toFinset) ∧
      (p ++ c).toFinset ∪ (D.erase c.toFinset).biUnion id = p.toFinset ∪ D.biUnion id := by
  have ds : List.Disjoint p c := by
    intro x hxp hxc
    exact Finset.disjoint_left.mp (h.path_disjoint _ hc)
      (List.mem_toFinset.mpr hxp) (List.mem_toFinset.mpr hxc)
  refine ⟨⟨append_isPath h.path cp ds link, fun _ he => h.admitted (Finset.mem_erase.mp he).2,
    ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hne, hem⟩ := Finset.mem_erase.mp he
    rw [List.toFinset_append, Finset.disjoint_union_left]
    exact ⟨h.path_disjoint e hem, h.pieces_disjoint _ hc e hem hne.symm⟩
  · intro e he f hf
    exact h.pieces_disjoint e (Finset.mem_erase.mp he).2 f (Finset.mem_erase.mp hf).2
  · have parts : c.toFinset ∪ (D.erase c.toFinset).biUnion id = D.biUnion id := by
      calc
        _ = (insert c.toFinset (D.erase c.toFinset)).biUnion id := by
          rw [Finset.biUnion_insert]; rfl
        _ = _ := by rw [Finset.insert_erase hc]
    rw [List.toFinset_append, Finset.union_assoc, parts]

/-- Cut off an admitted suffix. Its vertices become a new residual cycle and
the nonempty prefix becomes the new path, with unchanged covered support. -/
theorem cut_packing [DecidableEq α] {A D : Finset (Finset α)} {p c : List α}
    (h : IsPacking arc A (p ++ c) D) (hp : p ≠ []) (ok : c.toFinset ∈ A) :
    IsPacking arc A p (insert c.toFinset D) ∧
      p.toFinset ∪ (insert c.toFinset D).biUnion id = (p ++ c).toFinset ∪ D.biUnion id := by
  obtain ⟨np, _, ds⟩ := List.nodup_append'.mp h.path.2.1
  have apart (e : Finset α) (he : e ∈ D) : Disjoint p.toFinset e ∧ Disjoint c.toFinset e := by
    have d := h.path_disjoint e he
    rwa [List.toFinset_append, Finset.disjoint_union_left] at d
  have pc : Disjoint p.toFinset c.toFinset :=
    Finset.disjoint_left.mpr fun _ hp' hc' => ds (List.mem_toFinset.mp hp') (List.mem_toFinset.mp hc')
  refine ⟨⟨⟨hp, np, h.path.2.2.left_of_append⟩, Finset.insert_subset ok h.admitted,
    ?_, ?_⟩, by simp [List.toFinset_append, Finset.union_assoc]⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact pc
    · exact (apart e he).1
  · intro e he f hf hne
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (apart _ ((Finset.mem_insert.mp hf).resolve_left hne.symm)).2
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact (apart _ he).2.symm
    · exact h.pieces_disjoint e he f hf hne

private theorem reads_congr {σ τ : Equiv.Perm α} {p : List α} {hp : p ≠ []}
    (h : Reads σ p hp) (he : ∀ x ∈ p, τ x = σ x) : Reads τ p hp := by
  constructor
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    rw [he _ (List.getElem_mem ..)]
    exact List.isChain_iff_getElem.mp h.1 i hi
  · rw [he _ (List.getLast_mem hp), h.2]

/-- Glue the cyclic successor permutations of the path and of the chosen
traversals of the disjoint residual cycles. Off their union the result fixes
every vertex, including when the ambient graph is infinite. -/
theorem exists_packing_permutation [DecidableEq α] {A D : Finset (Finset α)} {p : List α}
    (h : IsPacking arc A p D) (genuine : ∀ C ∈ A, IsCycleSupport arc C) :
    ∃ σ : Equiv.Perm α, (∀ x ∈ p, σ x = p.formPerm x) ∧
      (∀ C ∈ D, ∃ (c : List α) (hc : IsPath arc c), c.toFinset = C ∧
        arc (c.getLast hc.1) (c.head hc.1) ∧ ∀ x ∈ c, σ x = c.formPerm x) ∧
      (∀ x, x ∉ p.toFinset ∪ D.biUnion id → σ x = x) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨p.formPerm, fun _ _ => rfl, by simp, ?_⟩
    intro x hx
    exact p.formPerm_apply_of_notMem (by simpa using hx)
  | @insert C D hnew ih =>
    have hcD : C ∈ insert C D := Finset.mem_insert_self ..
    obtain ⟨_, c, hc, ceq, close⟩ := genuine C (h.admitted hcD)
    have hold : IsPacking arc A p D := ⟨h.path, fun _ he => h.admitted (Finset.mem_insert_of_mem he),
      fun _ he => h.path_disjoint _ (Finset.mem_insert_of_mem he), fun _ he _ hf =>
        h.pieces_disjoint _ (Finset.mem_insert_of_mem he) _ (Finset.mem_insert_of_mem hf)⟩
    obtain ⟨σ, sp, sc, so⟩ := ih hold
    have cmem (x : α) : x ∈ c ↔ x ∈ C := by rw [← ceq, List.mem_toFinset]
    have dis (x : α) (hx : x ∈ C) : x ∉ p.toFinset ∪ D.biUnion id := by
      intro hor
      rcases Finset.mem_union.mp hor with hpath | he
      · exact Finset.disjoint_left.mp (h.path_disjoint _ hcD) hpath hx
      · obtain ⟨E, hE, hxE⟩ := Finset.mem_biUnion.mp he
        have hne : C ≠ E := fun eq => hnew (eq ▸ hE)
        exact Finset.disjoint_left.mp (h.pieces_disjoint _ hcD _ (Finset.mem_insert_of_mem hE) hne) hx hxE
    have old (x : α) (hx : x ∈ p.toFinset ∪ D.biUnion id) : c.formPerm x = x :=
      c.formPerm_apply_of_notMem (fun hh => dis x ((cmem x).mp hh) hx)
    refine ⟨c.formPerm.trans σ, ?_, ?_, ?_⟩
    · intro x hx
      simpa [old x (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))] using sp x hx
    · intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hE
      · refine ⟨c, hc, ceq, close, fun x hx => ?_⟩
        exact so _ (dis _ ((cmem _).mp (c.formPerm_apply_mem_of_mem hx)))
      · obtain ⟨e, he, eq, cl, loc⟩ := sc E hE
        refine ⟨e, he, eq, cl, fun x hx => ?_⟩
        have xm : x ∈ E := eq ▸ List.mem_toFinset.mpr hx
        have xx := old x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hE, xm⟩))
        simpa [xx] using loc x hx
    · intro x hx
      have hc' : x ∉ c := fun hin => hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨C, hcD, (cmem x).mp hin⟩))
      have hsmall : x ∉ p.toFinset ∪ D.biUnion id := by
        intro hh
        apply hx
        rcases Finset.mem_union.mp hh with hh | hh
        · exact Finset.mem_union_left _ hh
        · obtain ⟨E, he, hxe⟩ := Finset.mem_biUnion.mp hh
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, Finset.mem_insert_of_mem he, hxe⟩)
      simpa [c.formPerm_apply_of_notMem hc'] using so x hsmall

/-- Extend the successor permutation to the ambient vertex type by identity
off its support, while keeping the actual arc relation on the support. -/
def SupportedArc (arc : α → α → Prop) (F : Finset α) (x y : α) : Prop :=
  arc x y ∨ x ∉ F ∧ y = x

/-- The distinguished path and the real directed cycles displayed by a given
artificially closed packing. -/
structure Display [DecidableEq α] (arc : α → α → Prop) (A : Finset (Finset α))
    (F : Finset α) (start : α) (q : Cover (SupportedArc arc F) start)
    (p : List α) (D : Finset (Finset α)) : Prop where
  packing : IsPacking arc A p D
  support : p.toFinset ∪ D.biUnion id = F
  head : p.head packing.path.1 = start
  last : p.getLast packing.path.1 = q.last
  pathRead : Reads q.succ p packing.path.1
  cycles : ∀ C ∈ D, ∃ (c : List α) (hc : IsPath arc c), c.toFinset = C ∧
    arc (c.getLast hc.1) (c.head hc.1) ∧ Reads q.succ c hc.1

private theorem real_succ {σ : Equiv.Perm α} {p : List α} (hp : IsPath arc p)
    (hr : Reads σ p hp.1) {x : α} (hx : x ∈ p)
    (ok : x ≠ p.getLast hp.1 ∨ arc (p.getLast hp.1) (p.head hp.1)) : arc x (σ x) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases hh : i+1 < p.length
  · rw [List.isChain_iff_getElem.mp hr.1 i hh]
    exact List.isChain_iff_getElem.mp hp.2.2 i hh
  · have il : i = p.length-1 := by omega
    have lx : p[i] = p.getLast hp.1 := by simp [List.getLast_eq_getElem, il]
    rw [lx, hr.2]
    exact ok.elim (fun hn => (hn lx).elim) id

/-- Every actual packing of admitted directed cycles has a displayed
permutation cover with the prescribed start and end of its distinguished path. -/
theorem exists_display [DecidableEq α] {A D : Finset (Finset α)} {p : List α}
    (h : IsPacking arc A p D) (genuine : ∀ C ∈ A, IsCycleSupport arc C) :
    ∃ q, Display arc A (p.toFinset ∪ D.biUnion id) (p.head h.path.1) q p D := by
  let F := p.toFinset ∪ D.biUnion id
  obtain ⟨σ, sp, sc, so⟩ := exists_packing_permutation h genuine
  have pr := reads_congr (reads_formPerm h.path.1 h.path.2.1) sp
  have cr (C : Finset α) (hC : C ∈ D) :
      ∃ (c : List α) (hc : IsPath arc c), c.toFinset = C ∧
      arc (c.getLast hc.1) (c.head hc.1) ∧ Reads σ c hc.1 := by
    obtain ⟨c, hc, he, cl, matchC⟩ := sc C hC
    exact ⟨c, hc, he, cl, reads_congr (reads_formPerm hc.1 hc.2.1) matchC⟩
  have follows (x : α) (hn : x ≠ p.getLast h.path.1) : SupportedArc arc F x (σ x) := by
    by_cases hf : x ∈ F
    · left
      rcases Finset.mem_union.mp hf with hxp | hxD
      · exact real_succ h.path pr (List.mem_toFinset.mp hxp) (.inl hn)
      · obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hxD
        obtain ⟨c, hc, ce, close, read⟩ := cr C hC
        exact real_succ hc read (List.mem_toFinset.mp (ce.symm ▸ hxC)) (.inr close)
    · exact .inr ⟨hf, so x hf⟩
  exact ⟨⟨σ, p.getLast h.path.1, pr.2, follows⟩, h, rfl, rfl, rfl, pr, cr⟩

/-- The admissibility test used by the reachable-end rotation process. -/
def Displayable [DecidableEq α] (arc : α → α → Prop) (A : Finset (Finset α))
    (F : Finset α) (s : α) (q : Cover (SupportedArc arc F) s) : Prop :=
  ∃ p D, Display arc A F s q p D

private theorem turn_eq [DecidableEq α] {q : Cover arc start} {a b t : α}
    (h : arc q.last t) (ha : q.last = a) (hb : q.succ b = t) :
    (turn q t h).last = b ∧ (turn q t h).succ = (Equiv.swap a b).trans q.succ := by
  have pred : q.succ.symm t = b := q.succ.symm_apply_eq.mpr hb.symm
  refine ⟨pred, ?_⟩
  ext x
  simp only [turn, Equiv.trans_apply, Equiv.swap_apply_def, pred, ha]
  split_ifs <;> rfl

private theorem reads_untouched [DecidableEq α] {σ : Equiv.Perm α} {c : List α}
    {hc : c ≠ []} {a b : α} (h : Reads σ c hc) (ha : a ∉ c) (hb : b ∉ c) :
    Reads ((Equiv.swap a b).trans σ) c hc := by
  apply reads_congr h
  intro x hx
  have h₁ : x ≠ a := fun he => ha (he ▸ hx)
  have h₂ : x ≠ b := fun he => hb (he ▸ hx)
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem reads_cut [DecidableEq α] {σ : Equiv.Perm α} {p c : List α}
    (hp : p ≠ []) (hc : c ≠ []) (hn : (p++c).Nodup) (h : Reads σ (p++c) (by simp [hp])) :
    let τ := (Equiv.swap (c.getLast hc) (p.getLast hp)).trans σ
    Reads τ p hp ∧ Reads τ c hc := by
  let τ := (Equiv.swap (c.getLast hc) (p.getLast hp)).trans σ
  apply (reads_join_iff τ hp hc hn).mp
  have eq : (Equiv.swap (p.getLast hp) (c.getLast hc)).trans τ = σ := by
    ext x
    simp [τ, Equiv.swap_comm (c.getLast hc) (p.getLast hp)]
  rwa [eq]

variable [DecidableEq α] {A D : Finset (Finset α)} {s : α}
  {P : Cover (SupportedArc arc F) s} {p c : List α}

/-- Reopen the actual displayed cycle with its head at the supplied target,
preserving both the graph arcs and its recorded successor permutation. -/
theorem Display.open_at (H : Display arc A F s P p D) {C : Finset α}
    (hC : C ∈ D) (hsize : 3 ≤ C.card) {x : α} (hx : x ∈ C) :
    ∃ (l : List α) (hl : IsPath arc l), l.toFinset = C ∧ l.head hl.1 = x ∧
      Reads P.succ l hl.1 := by
  obtain ⟨l, hl, he, cl, read⟩ := H.cycles C hC
  let both (u v : α) := arc u v ∧ P.succ u = v
  have cyc : IsCycleSupport both C := by
    refine ⟨hsize, l, ⟨hl.1, hl.2.1, ?_⟩, he, cl, read.2⟩
    exact List.isChain_iff_getElem.mpr fun i hi =>
      ⟨List.isChain_iff_getElem.mp hl.2.2 i hi, List.isChain_iff_getElem.mp read.1 i hi⟩
  obtain ⟨l', hl', head, he', cl'⟩ := cyc.open_at hx
  refine ⟨l', ⟨hl'.1, hl'.2.1, hl'.2.2.imp fun _ _ h => h.1⟩, he', head, ?_⟩
  exact ⟨hl'.2.2.imp fun _ _ h => h.2, head ▸ cl'.2⟩

theorem Display.join (H : Display arc A F s P p D) (cp : IsPath arc c)
    (hc : c.toFinset ∈ D) (read : Reads P.succ c cp.1) (link : arc P.last (c.head cp.1)) :
    Display arc A F s (turn P (c.head cp.1) (.inl link)) (p++c) (D.erase c.toFinset) := by
  obtain ⟨pk, supp⟩ := join_packing H.packing cp hc (H.last ▸ link)
  obtain ⟨last, perm⟩ := turn_eq (.inl link : SupportedArc arc F P.last (c.head cp.1)) H.last.symm read.2
  refine ⟨pk, supp.trans H.support, ?_, ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil H.packing.path.1, H.head]
  · rw [last, List.getLast_append_of_ne_nil _ cp.1]
  · rw [perm]
    exact (reads_join_iff _ H.packing.path.1 cp.1 pk.path.2.1).mpr ⟨H.pathRead, read⟩
  · intro E hE
    obtain ⟨hne, hem⟩ := Finset.mem_erase.mp hE
    obtain ⟨l, hl, eq, cl, hr⟩ := H.cycles E hem
    have excl (x : α) (hx : x ∈ E → False) : x ∉ l :=
      fun h => hx (eq ▸ List.mem_toFinset.mpr h)
    refine ⟨l, hl, eq, cl, ?_⟩
    rw [perm]
    exact reads_untouched hr
      (excl _ (Finset.disjoint_left.mp (H.packing.path_disjoint E hem)
        (List.mem_toFinset.mpr (List.getLast_mem H.packing.path.1))))
      (excl _ (Finset.disjoint_left.mp (H.packing.pieces_disjoint _ hc _ hem hne.symm)
        (List.mem_toFinset.mpr (List.getLast_mem cp.1))))

theorem Display.cut (H : Display arc A F s P (p++c) D) (hp : p ≠ []) (hc : c ≠ [])
    (ok : c.toFinset ∈ A) (link : arc P.last (c.head hc)) :
    Display arc A F s (turn P (c.head hc) (.inl link)) p (insert c.toFinset D) := by
  obtain ⟨pk, supp⟩ := cut_packing H.packing hp ok
  have final := H.last
  rw [List.getLast_append_of_ne_nil _ hc] at final
  have cutedge := H.pathRead.1.rel_getLast_head_of_append hp hc
  obtain ⟨last, perm⟩ := turn_eq (.inl link : SupportedArc arc F P.last (c.head hc)) final.symm cutedge
  obtain ⟨rp, rc⟩ := reads_cut hp hc H.packing.path.2.1 H.pathRead
  refine ⟨pk, supp.trans H.support, ?_, last.symm, ?_, ?_⟩
  · simpa [List.head_append_of_ne_nil hp] using H.head
  · rwa [perm]
  · intro E hE
    rcases Finset.mem_insert.mp hE with rfl | hem
    · have cp : IsPath arc c := ⟨hc, (List.nodup_append'.mp H.packing.path.2.1).2.1,
        H.packing.path.2.2.right_of_append⟩
      exact ⟨c, cp, rfl, final ▸ link, perm ▸ rc⟩
    · obtain ⟨l, hl, eq, cl, hr⟩ := H.cycles E hem
      have excl (x : α) (hx : x ∈ p++c) : x ∉ l := fun h =>
        Finset.disjoint_left.mp (H.packing.path_disjoint E hem) (List.mem_toFinset.mpr hx)
          (eq ▸ List.mem_toFinset.mpr h)
      refine ⟨l, hl, eq, cl, ?_⟩
      rw [perm]
      exact reads_untouched hr
        (excl _ (List.mem_append_right _ (List.getLast_mem hc)))
        (excl _ (List.mem_append_left _ (List.getLast_mem hp)))

omit [DecidableEq α] in
private theorem reads_maps {σ : Equiv.Perm α} {l : List α} {hne : l ≠ []}
    (read : Reads σ l hne) {x : α} (hx : x ∈ l) : σ x ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases hn : i+1 < l.length
  · rw [List.isChain_iff_getElem.mp read.1 i hn]
    exact List.getElem_mem ..
  · have he : l[i] = l.getLast hne := by
      rw [List.getLast_eq_getElem]
      simp only [show i = l.length-1 by omega]
    rw [he, read.2]
    exact List.head_mem hne

theorem Display.map_support (H : Display arc A F s P p D) {x : α} (hx : x ∈ F) :
    P.succ x ∈ F := by
  rw [← H.support] at hx
  apply H.support.le
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (reads_maps H.pathRead (List.mem_toFinset.mp hx)))
  · obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨l, _, eq, _, hr⟩ := H.cycles C hC
    have hxl := List.mem_toFinset.mp (eq.symm ▸ hxC)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, eq ▸ List.mem_toFinset.mpr (reads_maps hr hxl)⟩)

private theorem display_of_reach {P₀ : Cover (SupportedArc arc F) s}
    (init : Displayable arc A F s P₀) (reach : Reach (Displayable arc A F s) P₀ P) :
    Displayable arc A F s P := by
  cases reach with
  | initial => exact init
  | turn _ _ _ ok => exact ok

private theorem reached_end_in_support [Fintype α] {P₀ : Cover (SupportedArc arc F) s}
    (init : Displayable arc A F s P₀) : ends (Displayable arc A F s) P₀ ⊆ F := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ : ∃ q, Reach (Displayable arc A F s) P₀ q ∧ q.last = x := by
    simpa [ends] using hx
  obtain ⟨l, T, H⟩ := display_of_reach init hq
  apply H.support.le
  rw [← H.last]
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getLast_mem H.packing.path.1))

/-- On an actual fixed packing support, form every legally reachable end.
Every interior outneighbor outside the invariant successor set lies on the
displayed path and closes a suffix of order at most k. -/
theorem exists_rotation_family [Fintype α] {p₀ : List α} {D₀ : Finset (Finset α)}
    (pk : IsPacking arc A p₀ D₀) (ho : IsOriented arc) (hk : 1 ≤ k)
    (genuine : ∀ C ∈ A, IsCycleSupport arc C)
    (longer : ∀ C, IsCycleSupport arc C → k < C.card → C ∈ A) :
    let F := p₀.toFinset ∪ D₀.biUnion id
    let s := p₀.head pk.path.1
    ∃ R Q : Finset α, R ⊆ F ∧ Q ⊆ F ∧ R.Nonempty ∧ R.card = Q.card ∧ s ∈ Q ∧
      ∀ v ∈ R, ∃ p D, ∃ h : IsPacking arc A p D,
        p.toFinset ∪ D.biUnion id = F ∧ p.head h.path.1 = s ∧ p.getLast h.path.1 = v ∧
        (∀ i (hi : i+1 < p.length), p[i] ∈ R → p[i+1] ∈ Q) ∧
        (∀ t ∈ F, arc v t → t ∉ Q → t ∈ p) ∧
        (∀ i (hi : i < p.length), arc v p[i] → p[i] ∉ Q → p.length ≤ i+k) := by
  dsimp only
  let F := p₀.toFinset ∪ D₀.biUnion id
  let s := p₀.head pk.path.1
  obtain ⟨P₀, init⟩ := exists_display pk genuine
  let good := Displayable arc A F s
  let R := ends good P₀
  let Q := R.image P₀.succ
  have initGood : good P₀ := ⟨p₀, D₀, init⟩
  have rF : R ⊆ F := reached_end_in_support initGood
  have qF : Q ⊆ F := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact init.map_support (rF hx)
  have sQ : s ∈ Q := start_mem_successors good P₀
  refine ⟨R, Q, rF, qF, ⟨P₀.last, end_mem Reach.initial⟩, (successors_card good P₀).symm,
    sQ, ?_⟩
  intro v hv
  obtain ⟨q, reach, rfl⟩ : ∃ q, Reach good P₀ q ∧ q.last = v := by simpa [R, ends] using hv
  obtain ⟨l, T, H⟩ := display_of_reach initGood reach
  refine ⟨l, T, H.packing, H.support, H.head, H.last, ?_, ?_, ?_⟩
  · intro i hi hr
    change l[i+1] ∈ R.image P₀.succ
    rw [← invariant reach, ← List.isChain_iff_getElem.mp H.pathRead.1 i hi]
    exact Finset.mem_image_of_mem _ hr
  · intro u hu ha hn
    change u ∈ F at hu
    rw [← H.support] at hu
    rcases Finset.mem_union.mp hu with h | h
    · exact List.mem_toFinset.mp h
    · obtain ⟨C, hC, huC⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c, cp, ce, head, read⟩ := H.open_at hC (genuine _ (H.packing.admitted hC)).1 huC
      have edge : arc q.last (c.head cp.1) := head ▸ ha
      have bad := forbidden_turn reach (head ▸ hn : c.head cp.1 ∉ Q)
        (.inl edge : SupportedArc arc F q.last (c.head cp.1))
      exact (bad ⟨_, _, H.join cp (ce.symm ▸ hC) read edge⟩).elim
  · intro i hi ha hn
    by_contra small
    have hdiff : l[i] ≠ l.head H.packing.path.1 := fun he => hn ((he.trans H.head).symm ▸ sQ)
    obtain ⟨a, c, na, nc, eq, head, cycle, size⟩ := long_suffix_split H.packing.path i hi hdiff
      (H.last ▸ ha) (by omega : k < l.length-i) hk ho
    have cutDisplay : Display arc A F s q (a++c) T := eq ▸ H
    have edge : arc q.last (c.head nc) := head ▸ ha
    have bad := forbidden_turn reach (head ▸ hn : c.head nc ∉ Q)
      (.inl edge : SupportedArc arc F q.last (c.head nc))
    exact bad ⟨_, _, cutDisplay.cut na nc (longer _ cycle size) edge⟩

end Rotation
end Thomasse
