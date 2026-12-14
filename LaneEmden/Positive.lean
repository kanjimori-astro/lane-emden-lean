module

public import LaneEmden.Coefficients

@[expose] public section

namespace LaneEmden
variable {K : Type*} [Field K] [CharZero K]
variable {n p q : K} {f : Coeff K}

/-- Positive-degree support after removal of the constant term. -/
def Nonconstant (f : Coeff K) : Prop := ∃ i j, (i ≠ 0 ∨ j ≠ 0) ∧ f i j ≠ 0

/-- When the cofactor is zero, a minimal nonconstant term has j = 3i.
This holds even for infinite arrays, with no convergence condition. -/
theorem Darboux.corner (h : Darboux n 0 0 0 f) (hf : Nonconstant f) :
    ∃ a, 0 < a ∧ f a (3*a) ≠ 0 ∧
      ∀ i j, (i ≠ 0 ∨ j ≠ 0) → f i j ≠ 0 → a ≤ i ∧ 3*a ≤ j := by
  let S := fun i j => (i ≠ 0 ∨ j ≠ 0) ∧ f i j ≠ 0
  have hb : ∀ i j, S i j →
      (∀ r, i = r+1 → ¬S r j) → (∀ s, j = s+1 → ¬S i s) → j = 3*i := by
    rintro i j ⟨hij, hn⟩ hr hs
    have rel : (3*(i : K) - (j : K)) * f i j = 0 := by
      cases i with
      | zero =>
        cases j with
        | zero => simp
        | succ j =>
          have e := h.col j
          have z : (j : K) * f 0 j = 0 := by
            by_cases hj : j = 0
            · simp [hj]
            · have hz : f 0 j = 0 := by
                by_contra hz
                exact hs j rfl ⟨Or.inr hj, hz⟩
              rw [hz, mul_zero]
          simpa [z] using e
      | succ i =>
        cases j with
        | zero =>
          have e := h.row i
          have z : (i : K) * f i 0 = 0 := by
            by_cases hi : i = 0
            · simp [hi]
            · have hz : f i 0 = 0 := by
                by_contra hz
                exact hr i rfl ⟨Or.inl hi, hz⟩
              rw [hz, mul_zero]
          simpa [z] using e
        | succ j =>
          have hx : f i (j+1) = 0 := by
            by_contra hne
            exact hr i rfl ⟨Or.inr (by omega), hne⟩
          have hy : f (i+1) j = 0 := by
            by_contra hne
            exact hs j rfl ⟨Or.inl (by omega), hne⟩
          simpa [hx, hy] using h.mix i j
    have e := (sub_eq_zero.mp ((mul_eq_zero.mp rel).resolve_right hn)).symm
    exact_mod_cast e
  obtain ⟨a, ha, h₁, h₂⟩ := supportCorner S hf (by simp [S]) hb
  exact ⟨a, ha, h₁.2, fun i j hpos hn => h₂ i j ⟨hpos, hn⟩⟩

/-- Shift the coefficient origin to (a,b). The two missing boundary
terms vanish by minimality, not by a division at a point on an axis. -/
theorem Darboux.shift (h : Darboux n 0 0 0 f) {a b : ℕ}
    (ha : 0 < a) (hb : b = 3*a)
    (hc : ∀ i j, (i ≠ 0 ∨ j ≠ 0) → f i j ≠ 0 → a ≤ i ∧ b ≤ j) :
    Darboux n 0 (2*a) ((n-3)*a) (fun i j => f (a+i) (b+j)) := by
  have hb' : 0 < b := by omega
  have cb : (b : K) = 3*a := by exact_mod_cast hb
  constructor
  · simp
  · intro i
    have z : f (a+i+1) (b-1) = 0 := by
      by_contra he
      have := (hc _ _ (Or.inl (by omega)) he).2
      omega
    have e := h.mix (a+i) (b-1)
    rw [z, Nat.sub_add_cancel (show 1 ≤ b by omega), mul_zero, add_zero] at e
    rw [← Nat.add_assoc, Nat.add_zero]
    push_cast [Nat.cast_sub (show 1 ≤ b by omega)] at e
    rw [cb] at e
    linear_combination e
  · intro j
    have z : f (a-1) (b+j+1) = 0 := by
      by_contra he
      have := (hc _ _ (Or.inr (by omega)) he).1
      omega
    have e := h.mix (a-1) (b+j)
    rw [z, Nat.sub_add_cancel (show 1 ≤ a by omega), mul_zero, zero_add] at e
    rw [Nat.add_zero, ← Nat.add_assoc]
    push_cast [Nat.cast_sub (show 1 ≤ a by omega)] at e
    rw [cb] at e
    linear_combination e
  · intro i j
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    have e := h.mix (a+i) (b+j)
    push_cast at e
    rw [cb] at e
    linear_combination e

/-- Lemma 3.6 in a stronger form. No finiteness of support is needed.
If p vanishes, n must be one of the three exceptional exponents. -/
theorem Darboux.exception (h : Darboux n 0 p q f)
    (h0 : f 0 0 ≠ 0) (hf : Nonconstant f) (hp : p = 0) :
    n = 0 ∨ n = 1 ∨ n = 5 := by
  by_cases hz : n = 0
  · exact Or.inl hz
  by_cases ho : n = 1
  · exact Or.inr (Or.inl ho)
  have hn := mul_ne_zero hz (sub_ne_zero.mpr ho)
  subst p
  have r := (mul_eq_zero.mp (h.compatibility h0)).resolve_left hn
  have hq : q = 0 := by linear_combination -r / 3
  subst q
  obtain ⟨a, ha, hne, hc⟩ := h.corner hf
  have hg := h.shift ha rfl hc
  have rg := (mul_eq_zero.mp (hg.compatibility hne)).resolve_left hn
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha.ne'
  have eq : (n-5) * (a : K) = 0 := by linear_combination -rg
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right ha')))

end LaneEmden
