import Thomasse.MarkedTerminal

namespace Thomasse.Marked

variable {α : Type*} [Fintype α] [DecidableEq α] {arc : α → α → Prop}

/-- The marked-entrance lemma from the three-page proof, with both alternatives
in its hypothesis and arbitrary ties in the choice of the critical piece. -/
theorem no_marked_entrance {L : Finset (Finset α)} {N k d : ℕ}
    (ho : IsOriented arc) (deg : MinOut arc d) (small : N ≤ 2*d+1) (hk : 1 ≤ k)
    (bound : PackingBound arc N L) (genuine : ∀ C ∈ L, IsCycleSupport arc C)
    (longer : ∀ C, IsCycleSupport arc C → k < C.card → C ∈ L) : Obstruction arc L N k := by
  classical
  intro A S B s t y D starts large maxS pack off cover order mark ht tl dis caseT te
  have init := state_of_mark bound genuine large pack off cover order mark ht tl te dis
  obtain ⟨F,y',st,maximal⟩ := max_state bound ht te init
  obtain ⟨p₀,D₀,h₀,head₀,support₀⟩ := st.packed
  have start : p₀.head h₀.path.1 = s := by
    simpa only [List.head?_eq_some_head h₀.path.1,Option.some.injEq] using head₀
  have family := Rotation.exists_rotation_family h₀ ho hk genuine longer
  dsimp only at family
  change p₀.toFinset ∪ D₀.biUnion id = F at support₀
  rw [support₀,start] at family
  obtain ⟨R,Q,hRF,hQF,neR,card,sQ,paths⟩ := family
  have cap := st.packed.cap bound ht te st.incomingOff
  apply Rotation.no_terminal_family (R := R) (Q := Q) (F := F) (z := N-k-F.card)
    ho deg hk small (by omega) hRF hQF neR card
  intro v hv
  obtain ⟨p,D',h,he,hs,hl,hn,whereF,cut⟩ := paths v hv
  exact st.terminalPath maximal ho longer starts bound large maxS ht te tl caseT
    h he hs hl sQ hn whereF cut

end Thomasse.Marked
