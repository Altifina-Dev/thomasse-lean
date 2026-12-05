import Thomasse.FiniteCore
import Thomasse.Tournament
import Mathlib.Data.Fintype.Card

namespace Thomasse

variable {α : Type*} {arc : α → α → Prop}

/-- Transfer a path from an induced subgraph to the original host. -/
theorem HasPath.of_induced {s : Finset α} {m : ℕ}
    (h : HasPath (fun u v : s => arc u.val v.val) m) : HasPath arc m := by
  obtain ⟨p, hp, hlen⟩ := h
  refine ⟨p.map Subtype.val, ⟨fun hnil => hp.1 (List.map_eq_nil_iff.mp hnil),
    hp.2.1.map Subtype.val_injective, ?_⟩,
    by simpa using hlen⟩
  exact (List.isChain_map _).mpr hp.2.2

theorem minOut_induced {s : Finset α} {d : ℕ}
    (hs : ∀ u ∈ s, ∃ t : Finset α, t ⊆ s ∧ t.card = d ∧ ∀ v ∈ t, arc u v) :
    MinOut (fun u v : s => arc u.val v.val) d := by
  classical
  intro u
  obtain ⟨t, hsub, heq, ht⟩ := hs u u.property
  let emb : t ↪ s := ⟨fun v => ⟨v.val, hsub v.property⟩, fun a b hab =>
    Subtype.ext (congrArg (fun x : s => (x : α)) hab)⟩
  refine ⟨t.attach.map emb, by simpa using heq, ?_⟩
  intro v hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
  exact ht _ w.property

/-- A regular tournament of an induced subgraph is a regular tournament of the host.
Isolation in the host follows separately from absence of the long path. -/
theorem tournament_of_induced {s : Finset α} {d : ℕ} {c : Finset s}
    (hc : IsRegularTournamentOn (fun u v : s => arc u.val v.val) d c) :
    IsRegularTournamentOn arc d (c.map (Function.Embedding.subtype _)) := by
  classical
  let emb : s ↪ α := Function.Embedding.subtype _
  change IsRegularTournamentOn arc d (c.map emb)
  refine ⟨by simpa using hc.1, ?_, ?_⟩
  · intro u hu v hv hne
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact hc.2.1 u' hu' v' hv' (fun h => hne (congrArg emb h))
  · intro u hu
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨t, hcard, hs⟩ := hc.2.2 u' hu'
    refine ⟨t.map emb, by simpa using hcard, ?_⟩
    intro v
    constructor
    · intro hv
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨hc', ha⟩ := (hs v').mp hv'
      exact ⟨Finset.mem_map.mpr ⟨v', hc', rfl⟩, ha⟩
    · rintro ⟨hv, ha⟩
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_map.mpr ⟨v', (hs v').mpr ⟨hv', ha⟩, rfl⟩

/-- The finite implication alone suffices for the theorem on any nonempty type.
Only induced graphs on finite sets of the original type enter the premise. -/
theorem strict_of_finite [Nonempty α] {d : ℕ} (ho : IsOriented arc) (deg : MinOut arc d)
    (finite_case : ∀ s : Finset α, s.Nonempty →
      MinOut (fun u v : s => arc u.val v.val) d →
      HasPath (fun u v : s => arc u.val v.val) (2*d+1) ∨
      Exceptional (fun u v : s => arc u.val v.val) d) :
    StrictStatement arc d := by
  classical
  refine ⟨?_, fun he => Exceptional.sharp ho he⟩
  by_cases h : HasPath arc (2*d+1)
  · exact Or.inl h
  right
  intro root
  obtain ⟨s, hs, hmin⟩ := finiteCore deg h root
  rcases finite_case s ⟨_, hs⟩ (minOut_induced hmin) with path | blocks
  · exact (h path.of_induced).elim
  · obtain ⟨c, hroot, hc⟩ := blocks ⟨root, hs⟩
    refine ⟨c.map (Function.Embedding.subtype _),
      Finset.mem_map.mpr ⟨(⟨root, hs⟩ : s), hroot, rfl⟩, ?_⟩
    exact (tournament_of_induced hc.tournament).isolated_of_no_path ho h

end Thomasse
