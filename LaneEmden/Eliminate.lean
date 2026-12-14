module

public import LaneEmden.Spectrum
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

namespace LaneEmden.Plane
open Polynomial IsLocalization
open scoped nonZeroDivisors
variable {K : Type*} [Field K]

private theorem clearElimination {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    {F G : R[X]} (hi : Irreducible F)
    (hd : F.natDegree ≠ 0) (h : ¬ F ∣ G) :
    ∃ A B : R[X], ∃ d : R, d ≠ 0 ∧ A*F + B*G = C d := by
  have hp := hi.isPrimitive hd
  have hf : Irreducible (F.map (algebraMap R L)) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hi
  have hnd : ¬ F.map (algebraMap R L) ∣ G.map (algebraMap R L) :=
    fun e => h (hp.dvd_of_fraction_map_dvd_fraction_map e)
  obtain ⟨a,b,he⟩ := hf.coprime_iff_not_dvd.mpr hnd
  obtain ⟨c,hc,ea⟩ := integerNormalization_spec R⁰ a
  obtain ⟨d,hdd,eb⟩ := integerNormalization_spec R⁰ b
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ea eb
  rw [mem_nonZeroDivisors_iff_ne_zero] at hc hdd
  refine ⟨C d * integerNormalization R⁰ a, C c * integerNormalization R⁰ b,
    c*d, mul_ne_zero hc hdd, ?_⟩
  apply Polynomial.map_injective (algebraMap R L) (IsFractionRing.injective R L)
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,ea,eb,map_C,map_C,map_C,_root_.map_mul,_root_.map_mul]
  linear_combination C (algebraMap R L c) * C (algebraMap R L d) * he

/-- Eliminate u, retaining a nonzero denominator in K[v]. -/
theorem eliminateU {F G : Bivar K} (hi : Irreducible F)
    (hd : F.natDegree ≠ 0) (h : ¬ F ∣ G) :
    ∃ A B : Bivar K, ∃ d : K[X], d ≠ 0 ∧ A*F + B*G = C d :=
  clearElimination (FractionRing K[X]) hi hd h

theorem eliminatePartial [CharZero K] {F : Bivar K} (hi : Irreducible F)
    (hd : F.natDegree ≠ 0) :
    ∃ A B : Bivar K, ∃ d : K[X], d ≠ 0 ∧ A*F + B*derivative F = C d := by
  apply eliminateU hi hd
  intro h
  exact hd (derivative_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt h
    (natDegree_derivative_lt hd)))

end LaneEmden.Plane
