import Thomasse.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Thomasse

variable {α : Type*} {arc : α → α → Prop} {d : ℕ} {s : Finset α}

/-- The tournament and degree conditions inside a finite vertex set. -/
def IsRegularTournamentOn (arc : α → α → Prop) (d : ℕ) (s : Finset α) : Prop :=
  s.card = 2*d+1 ∧
  (∀ u ∈ s, ∀ v ∈ s, u ≠ v → arc u v ∨ arc v u) ∧
  ∀ u ∈ s, ∃ t : Finset α, t.card = d ∧ ∀ v, v ∈ t ↔ v ∈ s ∧ arc u v

theorem IsRegularBlock.tournament (hs : IsRegularBlock arc d s) :
    IsRegularTournamentOn arc d s :=
  ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- A proper nonempty set sends an arc across its cut. Otherwise a vertex inside
has itself and all its outneighbors inside, while every vertex outside beats them all. -/
theorem IsRegularTournamentOn.cut_arc (ho : IsOriented arc)
    (hs : IsRegularTournamentOn arc d s) {c : Finset α} (hcs : c ⊆ s)
    (hc : c.Nonempty) (hx : ∃ x ∈ s, x ∉ c) :
    ∃ x ∈ s, x ∉ c ∧ ∃ a ∈ c, arc a x := by
  classical
  by_contra! h
  obtain ⟨a, ha⟩ := hc
  obtain ⟨x, hxs, hxc⟩ := hx
  obtain ⟨t, ht, htmem⟩ := hs.2.2 a (hcs ha)
  obtain ⟨w, hw, hwmem⟩ := hs.2.2 x hxs
  have haout : a ∉ t := fun ha' =>
    let loop := ((htmem a).mp ha').2
    ho loop loop
  have hsmall : insert a t ⊆ c := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha
    · obtain ⟨hbs, hab⟩ := (htmem b).mp hb
      by_contra hbc
      exact h b hbs hbc a ha hab
  have hlarge : c ⊆ w := by
    intro b hb
    refine (hwmem b).mpr ⟨hcs hb, ?_⟩
    have hne : b ≠ x := fun e => hxc (e ▸ hb)
    exact (hs.2.1 b (hcs hb) x hxs hne).resolve_left (h x hxs hxc b hb)
  have h₁ := Finset.card_le_card hsmall
  have h₂ := Finset.card_le_card hlarge
  rw [Finset.card_insert_of_notMem haout, ht] at h₁
  omega

/-- Insert a new vertex after its last inneighbor. The original root is preserved. -/
private theorem insert_after_inneighbor {x a : α} {tail : List α}
    (hpath : (a :: tail).IsChain arc)
    (hcomp : ∀ b ∈ a :: tail, arc b x ∨ arc x b)
    (htarget : ∃ b ∈ a :: tail, arc b x) :
    ∃ rest, (a :: rest).IsChain arc ∧ rest.Perm (x :: tail) := by
  classical
  induction tail generalizing a with
  | nil =>
    have hax : arc a x := by simpa using htarget
    exact ⟨[x], .cons_cons hax (.singleton x), .refl _⟩
  | cons b tail ih =>
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hpath
    by_cases h : ∃ u ∈ b :: tail, arc u x
    · obtain ⟨rest, hr, hp⟩ := ih hbt (fun u hu => hcomp u (.tail _ hu)) h
      exact ⟨b :: rest, .cons_cons hab hr, (hp.cons b).trans (.swap _ _ _)⟩
    · have hax : arc a x := by
        obtain ⟨u, hu, hux⟩ := htarget
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hux
        · exact False.elim (h ⟨u, hu, hux⟩)
      have hxb : arc x b := (hcomp b (by simp)).resolve_left fun hbx =>
        h ⟨b, by simp, hbx⟩
      exact ⟨x :: b :: tail, .cons_cons hax (.cons_cons hxb hbt), .refl _⟩

/-- A Hamilton path with a prescribed first vertex. The support equality also
records that the witness stays inside the finite tournament. -/
theorem IsRegularTournamentOn.hamilton_from (ho : IsOriented arc)
    (hs : IsRegularTournamentOn arc d s) {u : α} (hu : u ∈ s) :
    ∃ tail : List α, IsPath arc (u :: tail) ∧ ∀ v, v ∈ u :: tail ↔ v ∈ s := by
  classical
  let P (n : ℕ) := ∃ tail : List α, IsPath arc (u :: tail) ∧
    (u :: tail).toFinset ⊆ s ∧ tail.length = n
  have hzero : P 0 := ⟨[], ⟨by simp, by simp, .singleton _⟩, by simpa, rfl⟩
  obtain ⟨tail, hpath, hsub, hmax⟩ :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le s.card) hzero
  refine ⟨tail, hpath, fun v => ⟨fun hv => hsub (by simpa using hv), ?_⟩⟩
  intro hv
  by_contra hmiss
  have hin : (u :: tail).toFinset.Nonempty := ⟨u, by simp⟩
  obtain ⟨x, hxs, hxc, a, ha, hax⟩ := hs.cut_arc ho hsub hin ⟨v, hv, by simpa using hmiss⟩
  have hxp : x ∉ u :: tail := by simpa using hxc
  have hcomp : ∀ b ∈ u :: tail, arc b x ∨ arc x b := by
    intro b hb
    exact hs.2.1 b (hsub (by simpa using hb)) x hxs (fun e => hxp (e ▸ hb))
  obtain ⟨rest, hr, hp⟩ := insert_after_inneighbor hpath.2.2 hcomp ⟨a, by simpa using ha, hax⟩
  have hperm : (u :: rest).Perm (x :: u :: tail) := (hp.cons u).trans (.swap _ _ _)
  have hnd := hperm.symm.nodup (List.nodup_cons.mpr ⟨hxp, hpath.2.1⟩)
  have hnewsub : (u :: rest).toFinset ⊆ s := by
    intro b hb
    have hb' := hperm.mem_iff.mp (List.mem_toFinset.mp hb)
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hxs
    · exact hsub (List.mem_toFinset.mpr hb')
  have hcard := Finset.card_le_card hnewsub
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hcard
  have hmore : P rest.length := ⟨rest, ⟨by simp, hnd, hr⟩, hnewsub, rfl⟩
  have hbound := Nat.le_findGreatest (P := P) (show rest.length ≤ s.card by omega) hmore
  have hlen := hp.length_eq
  simp only [List.length_cons] at hlen
  omega

/-- Reversal preserves regularity, since the other vertices partition into
the incoming and outgoing neighbors at each vertex. -/
theorem IsRegularTournamentOn.reverse (ho : IsOriented arc)
    (hs : IsRegularTournamentOn arc d s) :
    IsRegularTournamentOn (fun u v => arc v u) d s := by
  classical
  refine ⟨hs.1, fun u hu v hv hne => (hs.2.1 u hu v hv hne).symm, ?_⟩
  intro u hu
  obtain ⟨t, ht, hmem⟩ := hs.2.2 u hu
  have hut : u ∉ t := fun h =>
    let loop := ((hmem u).mp h).2
    ho loop loop
  have hsub : insert u t ⊆ s := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hu
    · exact ((hmem v).mp hv).1
  refine ⟨s \ insert u t, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hut, ht, hs.1]
    omega
  · intro v
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hv, hne, hvt⟩
      exact ⟨hv, (hs.2.1 u hu v hv (Ne.symm hne)).resolve_left fun huv =>
        hvt ((hmem v).mpr ⟨hv, huv⟩)⟩
    · rintro ⟨hv, hvu⟩
      exact ⟨hv, fun e => ho hvu (e ▸ hvu), fun hvt => ho hvu ((hmem v).mp hvt).2⟩

theorem IsPath.reverse {p : List α} (hp : IsPath (fun u v => arc v u) p) :
    IsPath arc p.reverse :=
  ⟨by simpa using hp.1, by simpa using hp.2.1, List.isChain_reverse.mpr hp.2.2⟩

/-- A Hamilton path with a prescribed last vertex. -/
theorem IsRegularTournamentOn.hamilton_to (ho : IsOriented arc)
    (hs : IsRegularTournamentOn arc d s) {u : α} (hu : u ∈ s) :
    ∃ head : List α, IsPath arc (head ++ [u]) ∧ ∀ v, v ∈ head ++ [u] ↔ v ∈ s := by
  obtain ⟨tail, hp, hmem⟩ := (hs.reverse ho).hamilton_from (fun _ _ h => ho h) hu
  refine ⟨tail.reverse, by simpa using hp.reverse, ?_⟩
  intro v
  simpa [or_comm] using hmem v

/-- The length of a simple path whose vertex set is exactly the given set. -/
theorem path_length_of_spanning {p : List α} (hp : IsPath arc p)
    (hmem : ∀ v, v ∈ p ↔ v ∈ s) : p.length = s.card := by
  classical
  have he : p.toFinset = s := Finset.ext fun v => List.mem_toFinset.trans (hmem v)
  rw [← he, List.toFinset_card_of_nodup hp.2.1]

private theorem incoming_hasPath (ho : IsOriented arc) (hs : IsRegularTournamentOn arc d s)
    {u x : α} (hu : u ∈ s) (hx : x ∉ s) (hxu : arc x u) : HasPath arc (2*d+1) := by
  obtain ⟨tail, hp, hmem⟩ := hs.hamilton_from ho hu
  refine ⟨x :: u :: tail, ⟨by simp, List.nodup_cons.mpr ⟨fun h => hx ((hmem x).mp h), hp.2.1⟩,
    .cons_cons hxu hp.2.2⟩, ?_⟩
  rw [List.length_cons, path_length_of_spanning hp hmem, hs.1]

/-- Either orientation of an incident exterior arc gives the extra edge. -/
theorem IsRegularTournamentOn.incident_hasPath (ho : IsOriented arc)
    (hs : IsRegularTournamentOn arc d s) {u x : α}
    (hu : u ∈ s) (hx : x ∉ s) (h : arc x u ∨ arc u x) : HasPath arc (2*d+1) := by
  rcases h with h | h
  · exact incoming_hasPath ho hs hu hx h
  · obtain ⟨p, hp, hlen⟩ := incoming_hasPath (fun _ _ h' => ho h') (hs.reverse ho) hu hx h
    exact ⟨p.reverse, hp.reverse, by simpa using hlen⟩

/-- Under absence of the extra edge a regular tournament must be an isolated block. -/
theorem IsRegularTournamentOn.isolated_of_no_path (ho : IsOriented arc)
    (hs : IsRegularTournamentOn arc d s) (hno : ¬ HasPath arc (2*d+1)) :
    IsRegularBlock arc d s := by
  classical
  refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
  intro u hu v h
  by_contra hv
  exact hno (hs.incident_hasPath ho hu hv h.symm)

/-- A path starting in an isolated tournament stays there. -/
theorem IsRegularBlock.contains_chain (hs : IsRegularBlock arc d s)
    {u : α} {tail : List α} (hu : u ∈ s) (hp : (u :: tail).IsChain arc) :
    ∀ v ∈ u :: tail, v ∈ s := by
  induction tail generalizing u with
  | nil => simpa using hu
  | cons w tail ih =>
    obtain ⟨huw, hwt⟩ := List.isChain_cons_cons.mp hp
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hu
    · exact ih (hs.2.2.2 u hu w (.inl huw)) hwt v hv

/-- Isolation and completeness make intersecting regular blocks equal. -/
theorem IsRegularBlock.eq_of_common_vertex {t : Finset α} {u : α}
    (hs : IsRegularBlock arc d s) (ht : IsRegularBlock arc d t) (hus : u ∈ s) (hut : u ∈ t) :
    s = t := by
  have sub {a b : Finset α} (ha : IsRegularBlock arc d a) (hb : IsRegularBlock arc d b)
      (hua : u ∈ a) (hub : u ∈ b) : a ⊆ b := by
    intro v hv
    by_cases he : u = v
    · exact he ▸ hub
    · exact hb.2.2.2 u hub v (ha.2.1 u hua v hv he)
  exact Finset.Subset.antisymm (sub hs ht hus hut) (sub ht hs hut hus)

theorem Exceptional.minOut (he : Exceptional arc d) : MinOut arc d := by
  intro u
  obtain ⟨s, hu, hs⟩ := he u
  obtain ⟨t, ht, hmem⟩ := hs.2.2.1 u hu
  exact ⟨t, ht, fun v hv => ((hmem v).mp hv).2⟩

/-- In every nonempty union of exceptional blocks, even an infinite union,
the maximum simple path length is exactly twice the common degree. -/
theorem Exceptional.sharp [Nonempty α] (ho : IsOriented arc) (he : Exceptional arc d) :
    HasPath arc (2*d) ∧ ∀ n, HasPath arc n → n ≤ 2*d := by
  classical
  constructor
  · obtain ⟨u⟩ := ‹Nonempty α›
    obtain ⟨s, hu, hs⟩ := he u
    obtain ⟨tail, hp, hmem⟩ := hs.tournament.hamilton_from ho hu
    exact ⟨u :: tail, hp, (path_length_of_spanning hp hmem).trans hs.1⟩
  · rintro n ⟨p, hp, hlen⟩
    cases p with
    | nil => exact (hp.1 rfl).elim
    | cons u tail =>
      obtain ⟨s, hu, hs⟩ := he u
      have hsub : (u :: tail).toFinset ⊆ s := fun _ hv =>
        hs.contains_chain hu hp.2.2 _ (List.mem_toFinset.mp hv)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hp.2.1, hlen, hs.1] at hcard
      omega

section InternalDegrees

variable [DecidableRel arc]

/-- The internal incoming and outgoing neighborhoods, together with the vertex
itself, form a disjoint subset of the given vertex set. -/
private theorem neighborhood_union (ho : IsOriented arc) (J : Finset α) {v : α} (hv : v ∈ J) :
    (J.filter (arc v)).card + (J.filter (fun w => arc w v)).card + 1 ≤ J.card ∧
    ((J.filter (arc v)).card + (J.filter (fun w => arc w v)).card + 1 = J.card →
      ∀ w ∈ J, v ≠ w → arc v w ∨ arc w v) := by
  classical
  let O := J.filter (arc v)
  let I := J.filter fun w => arc w v
  have hdisj : Disjoint O I := Finset.disjoint_left.mpr fun _ hw₁ hw₂ =>
    ho (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hloop : ¬ arc v v := fun h => ho h h
  have hvout : v ∉ O ∪ I := by simp [O, I, hloop]
  have hsub : insert v (O ∪ I) ⊆ J := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hv
    · rcases Finset.mem_union.mp hw with h | h <;> exact (Finset.mem_filter.mp h).1
  have hcard : (insert v (O ∪ I)).card = O.card + I.card + 1 := by
    rw [Finset.card_insert_of_notMem hvout, Finset.card_union_of_disjoint hdisj]
  constructor
  · exact hcard ▸ Finset.card_le_card hsub
  · intro he w hw hne
    have hfull := Finset.eq_of_subset_of_card_le hsub (hcard.trans he).ge
    have hmem := Finset.mem_insert.mp (hfull.symm ▸ hw)
    rcases hmem with h | h
    · exact False.elim (hne h.symm)
    · rcases Finset.mem_union.mp h with hout | hin
      · exact .inl (Finset.mem_filter.mp hout).2
      · exact .inr (Finset.mem_filter.mp hin).2

private theorem sum_out_eq_sum_in (J : Finset α) :
    (∑ v ∈ J, (J.filter (arc v)).card) = ∑ v ∈ J, (J.filter (fun w => arc w v)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- The average internal outdegree in a finite oriented graph is at most half
the number of other vertices. This form selects one vertex for the rotation bound. -/
theorem exists_low_internal_outdegree (ho : IsOriented arc) (J : Finset α) (hne : J.Nonempty) :
    ∃ v ∈ J, 2 * (J.filter (arc v)).card + 1 ≤ J.card := by
  by_contra! h
  have hlt (v) (hv : v ∈ J) :
      (J.filter (fun w => arc w v)).card < (J.filter (arc v)).card := by
    have hp := (neighborhood_union ho J hv).1
    have hbad := h v hv
    omega
  have hsum := Finset.sum_lt_sum_of_nonempty hne hlt
  exact hsum.not_ge (sum_out_eq_sum_in (arc := arc) J).le

/-- The minimum internal outdegree bounds the order. -/
theorem order_lower_bound (ho : IsOriented arc) (hne : s.Nonempty)
    (hdeg : ∀ v ∈ s, d ≤ (s.filter (arc v)).card) : 2*d+1 ≤ s.card := by
  obtain ⟨v, hv, h⟩ := exists_low_internal_outdegree ho s hne
  have := hdeg v hv
  omega

/-- At the smallest possible nonempty order the tournament and its regularity
both follow from the degree condition. -/
theorem regular_of_order_le (ho : IsOriented arc) (hne : s.Nonempty)
    (hdeg : ∀ v ∈ s, d ≤ (s.filter (arc v)).card) (hsize : s.card ≤ 2*d+1) :
    IsRegularTournamentOn arc d s := by
  have hcard := le_antisymm hsize (order_lower_bound ho hne hdeg)
  have hinle (v) (hv : v ∈ s) :
      (s.filter (fun w => arc w v)).card ≤ (s.filter (arc v)).card := by
    have h := (neighborhood_union ho s hv).1
    have hvd := hdeg v hv
    omega
  have hbal (v) (hv : v ∈ s) :
      (s.filter (fun w => arc w v)).card = (s.filter (arc v)).card := by
    by_contra hne'
    have hlt := lt_of_le_of_ne (hinle v hv) hne'
    have hsum := Finset.sum_lt_sum hinle ⟨v, hv, hlt⟩
    exact hsum.not_ge (sum_out_eq_sum_in (arc := arc) s).le
  have hout (v) (hv : v ∈ s) : (s.filter (arc v)).card = d := by
    have h := (neighborhood_union ho s hv).1
    have he := hbal v hv
    have hd := hdeg v hv
    omega
  refine ⟨hcard, ?_, fun v hv => ⟨s.filter (arc v), hout v hv, fun _ => Finset.mem_filter⟩⟩
  intro v hv
  apply (neighborhood_union ho s hv).2
  rw [hbal v hv, hout v hv, hcard]
  omega

end InternalDegrees

end Thomasse
