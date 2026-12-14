module


@[expose] public section

/-! Coefficient support in the proof of Lemma 3.6.
The two minima need not in general occur in the same monomial.
The resonance at the first term of each row and column forces this here.
This file needs only Lean core. -/
namespace LaneEmden

theorem leastWitness {P : Nat → Prop} (h : ∃ m, P m) :
    ∃ a, P a ∧ ∀ i, P i → a ≤ i := by
  classical
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : ∃ i, i < m ∧ P i
    · obtain ⟨i, hi, hp⟩ := e
      exact ih i hi hp
    · exact ⟨m, hm, fun i hp => Nat.le_of_not_lt (fun hi => e ⟨i, hi, hp⟩)⟩

/-- South-west corners satisfy j=3i. Therefore both coordinatewise
minima are attained together and identify the common monomial factor. -/
theorem supportCorner (S : Nat → Nat → Prop)
    (hne : ∃ i j, S i j) (hzero : ¬ S 0 0)
    (balance : ∀ i j, S i j →
      (∀ r, i = r + 1 → ¬ S r j) →
      (∀ s, j = s + 1 → ¬ S i s) → j = 3 * i) :
    ∃ a, 0 < a ∧ S a (3 * a) ∧
      ∀ i j, S i j → a ≤ i ∧ 3 * a ≤ j := by
  obtain ⟨a, ha, haMin⟩ := leastWitness (P := fun i => ∃ j, S i j) hne
  obtain ⟨d, had, hdMin⟩ := leastWitness ha
  obtain ⟨b, hb, hbMin⟩ := leastWitness (P := fun j => ∃ i, S i j)
    ⟨d, a, had⟩
  obtain ⟨c, hcb, hcMin⟩ := leastWitness hb
  have hd := balance a d had
    (fun r h hr => by have := haMin r ⟨d, hr⟩; omega)
    (fun s h hs => by have := hdMin s hs; omega)
  have hbc := balance c b hcb
    (fun r h hr => by have := hcMin r hr; omega)
    (fun s h hs => by have := hbMin s ⟨c, hs⟩; omega)
  have hac := haMin c ⟨b, hcb⟩
  have hbd := hbMin d ⟨a, had⟩
  have heq : b = 3 * a := by omega
  rw [hd] at had
  refine ⟨a, ?_, had, ?_⟩
  · by_cases h : a = 0
    · subst a
      exact False.elim (hzero had)
    · omega
  · intro i j hs
    have := hbMin j ⟨i, hs⟩
    exact ⟨haMin i ⟨j, hs⟩, by omega⟩

end LaneEmden
