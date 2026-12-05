import Thomasse.FirstRegion
import Thomasse.FirstConnectivity
import Thomasse.FirstCount
import Thomasse.InductiveBounds

namespace Thomasse

variable {α : Type*} [DecidableEq α] {arc : α → α → Prop}

private theorem traversal_ends {K : Finset α} {k : ℕ} {p : List α} {v : α}
    (hp : IsPath arc p) (endAt : p.getLast? = some v) (support : p.toFinset = K)
    (size : k = K.card) : LongEnd arc K k v := by
  obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp endAt
  refine ⟨t.reverse,by simpa using List.nodup_reverse.mpr hp.2.1,?_,?_,?_⟩
  · simpa using (List.isChain_reverse.mpr hp.2.2 :
      (t ++ [v]).reverse.IsChain (fun x y => arc y x))
  · intro w hw
    rw [← support,List.mem_toFinset]
    simpa [List.mem_cons,or_comm] using hw
  · rw [size,← support,List.toFinset_card_of_nodup hp.2.1]
    simp

private theorem starts_of_strong {U K : Finset α} {k : ℕ} (hku : K ⊆ U)
    (hne : K.Nonempty) (hk : 0 < k) (ends : ∀ v ∈ K, LongEnd (fun x y => arc y x) K k v)
    (strong : ∀ C ⊆ U, C.Nonempty → C ≠ U → ∃ c ∈ C, ∃ v ∈ U, v ∉ C ∧ arc c v) :
    ∀ u ∈ U, ∃ t : List α, IsPath arc (u::t) ∧ (u::t).length = k ∧ (u::t).toFinset ⊆ U := by
  obtain ⟨R,kr,ru,closed,terminal,_⟩ := least_region_of_long_ends hku ends
  have same : R = U := by
    apply Finset.Subset.antisymm ru
    intro u hu
    by_contra h
    have hnon : (U \ R).Nonempty := ⟨u,Finset.mem_sdiff.mpr ⟨hu,h⟩⟩
    obtain ⟨z,hz⟩ := hne
    have ine : U \ R ≠ U := fun eq =>
      (Finset.mem_sdiff.mp (eq ▸ hku hz)).2 (kr hz)
    obtain ⟨v,hv,w,hw,hn,edge⟩ := strong _ Finset.sdiff_subset hnon ine
    have hwr : w ∈ R := by by_contra hh; exact hn (Finset.mem_sdiff.mpr ⟨hw,hh⟩)
    exact (Finset.mem_sdiff.mp hv).2 (closed w hwr v (Finset.mem_sdiff.mp hv).1 edge)
  subst R
  intro u hu
  obtain ⟨t,hp,hm,hlen⟩ := (terminal u hu).truncate hk
  refine ⟨t.reverse,by simpa using hp.reverse,by simpa using hlen,?_⟩
  intro z hz
  apply hm z
  simpa [List.mem_cons,or_comm] using List.mem_toFinset.mp hz

/-- The first marked-entrance application separates a strong reachable region
from the maximizing witness. Its exterior targets and the witness end give the degree bound. -/
theorem first_exterior [Fintype α] {N d : ℕ} {outside : α} {K : Finset α} {L}
    (ho : IsOriented arc) (deg : MinOut arc d) (upper : N ≤ 2*d+1)
    (crit : CriticalAdmission arc N outside K L)
    (obstruction : Marked.Obstruction arc L N K.card) :
    Nonempty (FirstRegion arc L N K.card d) := by
  classical
  let k := K.card
  have hk : 0 < k := Finset.card_pos.mpr crit.nonempty
  have startsK (u) (hu : u ∈ K) := crit.traversal hu
  have endsK (u) (hu : u ∈ K) : LongEnd arc K k u := by
    rcases crit.critical with cyc | rfl
    · obtain ⟨p,hp,he,hs,_⟩ := cyc.end_at hu
      exact traversal_ends hp he hs rfl
    · obtain rfl := Finset.mem_singleton.mp hu
      exact ⟨[],by simp,by simp,by simp,by simp [k]⟩
  have revEnds (u) (hu : u ∈ K) : LongEnd (fun x y => arc y x) K k u := by
    obtain ⟨p,hp,hh,_,hs⟩ := startsK u hu
    apply traversal_ends (p := p.reverse)
    · exact hp.reverse
    · simpa using hh
    · simpa using hs
    · rfl
  obtain ⟨y,D,pack,off,large,maxPack,maxCycles⟩ := crit.max_off
  let S := D.biUnion id
  let W := (y.toFinset ∪ S)ᶜ
  have hKW : K ⊆ W := by
    have sep := (Marked.disjoint_support.mpr off).symm
    exact fun v hv => Finset.mem_compl.mpr (Finset.disjoint_left.mp sep hv)
  obtain ⟨U,ku,uw,uclosed,ends,least⟩ := least_region_of_long_ends hKW endsK
  have offU : PackingOff U y D := by
    apply Marked.disjoint_support.mp
    exact Finset.disjoint_left.mpr (fun z hz hu => Finset.mem_compl.mp (uw hu) hz)
  have maximal : Marked.MaxEligible arc L K (packingOrder y D) S := by
    refine ⟨⟨_,_,pack,off,rfl,rfl⟩,?_⟩
    rintro S' ⟨p,T,pp,po,rfl,eq⟩ sub
    exact (Finset.eq_of_subset_of_card_le sub (maxCycles _ _ pp po eq)).symm
  have blockMark {u s : α} (hu : u ∈ U) (edge : arc u s)
      (mark : Marked.Mark arc S y s) : False := by
    obtain ⟨t,hp,hm,hl⟩ := (ends u hu).truncate hk
    have sub : (t++[u]).toFinset ⊆ U := fun z hz => hm z (List.mem_toFinset.mp hz)
    have dis : Disjoint (t++[u]).toFinset (y.toFinset ∪ S) := Finset.disjoint_left.mpr
      (fun z hz => Finset.mem_compl.mp (uw (sub hz)))
    apply obstruction (A := K) (fun v hv => by
      obtain ⟨p,pp,hh,pl,ps⟩ := startsK v hv
      exact ⟨p,pp,hh,pl,ps.subset⟩) (by dsimp [k] at *; omega) maximal
      pack off rfl rfl mark hp (by simpa [k] using hl.ge) dis (.inr maxPack)
    exact ⟨u,by simp,edge⟩
  let M := S.filter fun v => ∃ u ∈ U, arc u v
  have ms : M ⊆ S := Finset.filter_subset _ _
  have exits (u) (hu : u ∈ U) (v) (edge : arc u v) : v ∈ U ∨ v ∈ M := by
    by_cases vs : v ∈ S
    · exact .inr (Finset.mem_filter.mpr ⟨vs,u,hu,edge⟩)
    · have vy : v ∉ y := fun h => blockMark hu edge (.inl h)
      exact .inl (uclosed u hu v (by simp [W,vy,vs]) edge)
  let w := y.getLast pack.path.1
  have noM {v} (hm : v ∈ M) : ¬ arc w v := by
    obtain ⟨vs,u,hu,edge⟩ := Finset.mem_filter.mp hm
    exact fun hwv => blockMark hu edge (.inr ⟨vs,w,List.getLast?_eq_some_getLast _,hwv⟩)
  have wcover (v) (edge : arc w v) : v ∈ y ∨ v ∈ S := by
    by_contra! h
    have fresh : v ∉ Marked.support y D := by simpa [Marked.support,S] using h
    have enter : Marked.Enters arc y v := ⟨w,List.getLast?_eq_some_getLast _,edge⟩
    by_cases hv : v ∈ K
    · obtain ⟨p,hp,hh,hlen,hs⟩ := startsK v hv
      have bigger := Marked.append_path pack hp enter hh (hs ▸ (Marked.disjoint_support.mpr off).symm)
      have cap := crit.bound _ _ bigger
      simp only [packingOrder,List.length_append,hlen] at cap large
      omega
    · have bigger := Marked.append_path pack (by simp [IsPath] : IsPath arc [v]) enter rfl
        (by simpa using fresh)
      have away : PackingOff K (y++[v]) D :=
        ⟨by simpa [Finset.disjoint_union_left] using And.intro hv off.1,off.2⟩
      have cap := maxPack _ _ bigger away
      simp [packingOrder] at cap
  obtain ⟨T,ht,targets⟩ := deg w
  let Y := T.filter fun v => v ∈ y
  have ysmall := witness_internal_targets ho crit pack off large maxCycles Y
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun v hv => targets v (Finset.mem_filter.mp hv).1)
  have all : T ⊆ (S \ M) ∪ Y := by
    intro v hv
    rcases wcover v (targets v hv) with hy | hs
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,hy⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs,fun hm => noM hm (targets v hv)⟩)
  have estimate := (Finset.card_le_card all).trans (Finset.card_union_le ..)
  rw [Finset.card_sdiff_of_subset ms,ht] at estimate
  have mcard := Finset.card_le_card ms
  obtain ⟨z,hz⟩ := crit.nonempty
  obtain ⟨p,hp,_,pl,ps⟩ := startsK z hz
  have pk : IsPacking arc L p D := ⟨hp,pack.admitted,
    fun c hc => ps ▸ (off.2 c hc).symm,pack.pieces_disjoint⟩
  have sum : (∑ c ∈ D, c.card) = S.card := by
    exact (Finset.card_biUnion (t := id) (fun _ hc _ hb ne => pack.pieces_disjoint _ hc _ hb ne)).symm
  have ncap := crit.bound _ _ pk
  rw [packingOrder,pl,sum] at ncap
  have small : M.card ≤ d := by omega
  have lower : N - S.card - k ≤ d - M.card := by dsimp [k]; omega
  have capU (p) (pp : IsPath arc p) (sub : p.toFinset ⊆ U) : p.length ≤ k+(d-M.card) := by
    have good : IsPacking arc L p D := ⟨pp,pack.admitted,
      fun C hc => (offU.2 C hc).symm.mono_left sub,pack.pieces_disjoint⟩
    have cap := crit.bound _ _ good
    rw [packingOrder,sum] at cap
    omega
  have strong := first_region_strong ho hk ku endsK (fun v hv => by
    obtain ⟨p,pp,hhead,_,ps⟩ := startsK v hv
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hhead
    exact ⟨t,pp,ps⟩) (fun R rU kr closed => least R (rU.trans uw) kr
      (fun u hu v hv edge => closed u hu v (uclosed u (rU hu) v hv edge) edge))
    (fun u hu => degree_inside deg (exits u hu)) capU
  refine ⟨⟨U,M,D,y,pack,offU,large,⟨z,ku hz⟩,ms,small,lower,exits,strong,
    starts_of_strong ku crit.nonempty hk revEnds strong,?_⟩⟩
  intro m hm
  obtain ⟨_,u,hu,edge⟩ := Finset.mem_filter.mp hm
  obtain ⟨t,hp,ht,hl⟩ := (ends u hu).truncate hk
  exact ⟨t ++ [u],hp,by simpa using hl.ge,
    fun v hv => ht v (List.mem_toFinset.mp hv),by simpa using edge⟩

end Thomasse
