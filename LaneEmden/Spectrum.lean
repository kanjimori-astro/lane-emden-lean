module

public import LaneEmden.Axes
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace LaneEmden
variable {K : Type*} [Field K] [CharZero K]

/-- The last arithmetic step at the second saddle when n = 2.
We need no irrationality or choice of square root. -/
theorem noWeightTwo (r : K) (hr : r^2 = 17) (i j : ℕ) :
    (i : K) * ((3 + r) / 2) + (j : K) * ((3 - r) / 2) ≠ 1 := by
  intro h
  have hw : 3 * ((i : K) + j) - 2 = -((i : K) - j) * r := by
    linear_combination 2 * h
  have sq : (3 * ((i : K) + j) - 2)^2 = ((i : K) - j)^2 * 17 := by
    rw [hw, mul_pow, neg_sq, hr]
  have zi : (3 * ((i : ℤ) + j) - 2)^2 = ((i : ℤ) - j)^2 * 17 := by
    exact_mod_cast sq
  have m := congrArg (Int.castRingHom (ZMod 3)) zi
  simp only [map_pow, map_sub, map_mul, map_add, map_ofNat] at m
  have key : ∀ x : ZMod 3, (-2 : ZMod 3)^2 ≠ x^2 * 17 := by decide
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_sub] at m
  exact key _ m

/-- Arithmetic from the last coefficient comparison in Lemma 3.18.
A nonzero constant or linear z coefficient is impossible for k ≥ 2. -/
theorem saddleOrder {k r l : ℕ} {a g : ℝ}
    (hs : a*g < 0) (he : (r:ℝ)*a + (l:ℝ)*g = (k:ℝ)*a) :
    k ≤ r := by
  by_contra! h
  have hpos : 0 < (k : ℝ) - r := sub_pos.mpr (by exact_mod_cast h)
  have hneg := mul_neg_of_pos_of_neg hpos hs
  have hn : 0 ≤ (l : ℝ) * g^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have eq : ((k : ℝ) - r)*(a*g) = (l : ℝ)*g^2 := by linear_combination -g*he
  exact (not_lt.mpr hn) (eq ▸ hneg)

/-- Finish the classification once the two saddle estimates and the
lowest homogeneous term condition at (-1,2) are available. -/
theorem classificationFinish {n : K} {p q : ℕ}
    (positive : 0 < p)
    (compat : (n-2)*(p:K) = 3*(q:K))
    (first : p ≤ 1)
    (second : 0 < q → q ≤ 1)
    (atTwo : n = 2 → ∃ (r : K) (i j : ℕ), r^2 = 17 ∧
      (i:K)*((3+r)/2) + (j:K)*((3-r)/2) = 1) :
    n = 5 := by
  have ep : p = 1 := by omega
  rw [ep, Nat.cast_one, mul_one] at compat
  by_cases h : q = 0
  · rw [h, Nat.cast_zero, mul_zero] at compat
    obtain ⟨r, i, j, hr, he⟩ := atTwo (sub_eq_zero.mp compat)
    exact False.elim (noWeightTwo r hr i j he)
  · have eq : q = 1 := by have := second (Nat.pos_of_ne_zero h); omega
    rw [eq, Nat.cast_one, mul_one] at compat
    linear_combination compat

end LaneEmden
