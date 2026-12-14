module

public import LaneEmden.Support
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Chapter 3, coefficient formulation. f i j denotes [u^i v^j] F.
We keep arbitrary coefficients over any field of characteristic zero. -/
namespace LaneEmden
variable {K : Type*} [Field K] [CharZero K]
abbrev Coeff (K : Type*) := ℕ → ℕ → K

/-- Every coefficient equation in XF = (c - p u + q v) F,
with separate boundary equations to avoid negative subscripts. -/
structure Darboux (n c p q : K) (f : Coeff K) : Prop where
  origin : c * f 0 0 = 0
  row : ∀ i : ℕ, (3 * ((i : K)+1)-c) * f (i+1) 0 = ((i : K)-p) * f i 0
  col : ∀ j : ℕ, (-((j : K)+1)-c) * f 0 (j+1) = (q-j) * f 0 j
  mix : ∀ i j : ℕ,
    (3 * ((i : K)+1) - ((j : K)+1) - c) * f (i+1) (j+1) =
      ((i : K) - ((j : K)+1) - p) * f i (j+1) +
      (n * ((i : K)+1) - j + q) * f (i+1) j

variable {n c p q : K} {f : Coeff K}

/-- First half of Lemma 3.3. Nonvanishing on both axes forces
nonvanishing at the origin, and the constant cofactor vanishes. -/
theorem Darboux.center (h : Darboux n c p q f)
    (hr : ∃ i, f i 0 ≠ 0) (hc : ∃ j, f 0 j ≠ 0) :
    c = 0 ∧ f 0 0 ≠ 0 := by
  obtain ⟨i, hi, mi⟩ := leastWitness hr
  obtain ⟨j, hj, mj⟩ := leastWitness hc
  have e : 3 * (i : K) = c := by
    cases i with
    | zero => simpa using ((mul_eq_zero.mp h.origin).resolve_right hi).symm
    | succ i =>
      have z : f i 0 = 0 := by
        by_contra hne
        have := mi i hne
        omega
      have a := h.row i
      rw [z, mul_zero] at a
      simpa using sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right hi)
  have d : -(j : K) = c := by
    cases j with
    | zero => simpa using ((mul_eq_zero.mp h.origin).resolve_right hj).symm
    | succ j =>
      have z : f 0 j = 0 := by
        by_contra hne
        have := mj j hne
        omega
      have a := h.col j
      rw [z, mul_zero] at a
      simpa using sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right hj)
  have hn : 3 * i + j = 0 := by
    have hz : 3 * (i : K) + (j : K) = 0 := by rw [e, ← d, neg_add_cancel]
    exact_mod_cast hz
  have hi0 : i = 0 := by omega
  subst i
  exact ⟨by simpa using e.symm, hi⟩

omit [CharZero K] in
/-- Leading terms on the axes determine the coefficients of the cofactor.
For finite support i and j are the respective degrees. -/
theorem Darboux.degrees (h : Darboux n c p q f)
    {i j : ℕ} (hi : f i 0 ≠ 0) (hj : f 0 j ≠ 0)
    (hi' : f (i+1) 0 = 0) (hj' : f 0 (j+1) = 0) :
    p = (i : K) ∧ q = (j : K) := by
  have hx := (h.row i).symm
  have hy := (h.col j).symm
  rw [hi', mul_zero] at hx
  rw [hj', mul_zero] at hy
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hi)).symm,
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hj)⟩

/-- Lemma 3.4. Direct comparison through u v³ avoids rational series. -/
theorem Darboux.compatibility (h : Darboux n 0 p q f) (h0 : f 0 0 ≠ 0) :
    n * (n - 1) * ((n - 2)*p - 3*q) = 0 := by
  have a := h.row 0
  have b := h.col 0
  have d := h.col 1
  have e := h.col 2
  have r := h.mix 0 0
  have s := h.mix 0 1
  have t := h.mix 0 2
  norm_num at a b d e r s t
  have x : f 1 0 = -p * f 0 0 / 3 := by linear_combination a / 3
  have y : f 0 1 = -q * f 0 0 := by linear_combination -b
  have z : f 0 2 = q * (q-1) * f 0 0 / 2 := by
    rw [y] at d
    linear_combination -d / 2
  have w : f 0 3 = -q*(q-1)*(q-2)*f 0 0 / 6 := by
    rw [z] at e
    linear_combination -e / 3
  have m : f 1 1 = ((-1-p)*f 0 1 + (n+q)*f 1 0) / 2 := by
    linear_combination r / 2
  have l : f 1 2 = (-2-p)*f 0 2 + (n-1+q)*f 1 1 := by
    linear_combination s
  rw [l, m, w, z, y, x] at t
  apply (mul_eq_zero.mp (show n*(n-1)*((n-2)*p-3*q) * f 0 0 = 0 from ?_)).resolve_right h0
  linear_combination 6 * t

end LaneEmden
