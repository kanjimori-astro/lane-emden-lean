module

public import LaneEmden.Fractions

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [CharZero K]
variable {D : Derivation K Ω Ω} {n c : K} {u v w : Ω}

/-- At (3,0), U is a unit and V has order one. -/
theorem monoOrder {U V : K[X]} (hu : U.coeff 0 = 3) (hv : V.coeff 0 = 0)
    (h1 : V.coeff 1 = 1) (hc : c ≠ 0) (i j : ℕ) :
    X^j ∣ arc U V (mono c i j) ∧ (arc U V (mono c i j)).coeff j ≠ 0 := by
  obtain ⟨B,hb⟩ : X ∣ V := X_dvd_iff.mpr hv
  have b0 : B.coeff 0 = 1 := by rw [← coeff_X_mul,← hb]; exact h1
  have e : arc U V (mono c i j) = X^j * (C c * U^i * B^j) := by
    simp only [mono,map_mul,map_pow,arc_C,arc_X,C_comp,X_comp,hb,mul_pow]
    ring
  rw [e]
  refine ⟨dvd_mul_right _ _,?_⟩
  have cp := coeff_X_pow_mul (C c * U^i * B^j) j 0
  rw [zero_add] at cp
  rw [cp]
  change constantCoeff (C c * U^i * B^j) ≠ 0
  rw [map_mul,map_mul,map_pow,map_pow,constantCoeff_apply,coeff_C_zero,constantCoeff_apply,
    constantCoeff_apply,hu,b0,one_pow,mul_one]
  exact mul_ne_zero hc (pow_ne_zero _ (by norm_num))

/-- The first j coefficients vanish. At index j the two weight terms
cancel each other, whereas the inhomogeneous term has nonzero coefficient. -/
theorem primitiveImpossible (n : K) (F : Bivar K) (hc : c ≠ 0) (i j : ℕ)
    (he : fieldOp n F = weight n i j * F + mono c i j) : False := by
  obtain ⟨U,V,h,hv⟩ := (firstDirection n).jet j
  obtain ⟨ord,ne⟩ := monoOrder h.u0 h.v0 hv hc i j
  have w0 : (arc U V (weight n i j)).coeff 0 = 2*(j:K) := by
    have mul (A B : K[X]) : (A*B).coeff 0 = A.coeff 0 * B.coeff 0 := map_mul constantCoeff A B
    simp only [weight,map_mul,map_add,map_sub,map_one,arc_X,arc_C,C_comp,X_comp,
      mul,coeff_add,coeff_sub,coeff_C_zero,h.u0,h.v0]
    simp
    ring
  have eq (r : ℕ) (hr : r ≤ j) (hd : X^r ∣ arc U V F) :
      (2*(r:K)-2*(j:K))*(arc U V F).coeff r = (arc U V (mono c i j)).coeff r := by
    have e := h.chain F r (by omega)
    rw [he,map_add,map_mul,coeff_add,coeffAtOrder _ hd,w0] at e
    linear_combination e
  have vanish (r : ℕ) (hr : r < j) : (arc U V F).coeff r = 0 := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      have e := eq r hr.le (X_pow_dvd_iff.mpr fun s hs => ih s hs (by omega))
      rw [X_pow_dvd_iff.mp ord r hr] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr
        (by exact_mod_cast (show 2*r ≠ 2*j by omega)))
  have e := eq j le_rfl (X_pow_dvd_iff.mpr vanish)
  rw [sub_self,zero_mul] at e
  exact ne e.symm

theorem Orbit.noPrimitive [IsAlgClosed K] (h : Orbit D n u v)
    (hn : n ≠ 0) (ho : n ≠ 1) (hf : n ≠ 5) (hu : u ≠ 0) (hv : D v ≠ 0)
    (hw : w ∈ phaseField (⊥ : FieldOver K Ω) u v) : D w ≠ 1 := by
  intro hd
  obtain ⟨F,G,hr,hg,he⟩ := asFraction hw
  have e := h.fractionIdentity hn ho hf hu hv he (a := 0) (b := 1) (by simp [hd])
  have gn : G ≠ 0 := fun z => hg (by rw [z,map_zero])
  obtain ⟨c,i,j,hc,rfl⟩ := invariantMono hn ho hf gn (denominatorInvariant hr e)
  rw [monoField,map_zero,map_zero,map_one,map_one] at e
  apply primitiveImpossible n F hc i j
  apply mul_right_cancel₀ gn
  linear_combination e

end LaneEmden.Plane
