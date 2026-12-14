module

public import LaneEmden.Vanishing
public import LaneEmden.Eliminate

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
variable {K : Type*} [Field K]

/-- A polynomial with a simple parameter V has exactly the same order
after substitution as its multiplicity at the center of V. -/
theorem compOrder {d V : K[X]} {b : K} (hd : d ≠ 0)
    (hb : V.coeff 0 = b) (hv : V.coeff 1 = 1) :
    (d.comp V).coeff (d.rootMultiplicity b) ≠ 0 := by
  let m := d.rootMultiplicity b
  obtain ⟨e,he,hn⟩ := d.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd b
  obtain ⟨G,hg⟩ : X ∣ V - C b := X_dvd_iff.mpr (by rw [coeff_sub,coeff_C_zero,hb,sub_self])
  have g0 : G.coeff 0 = 1 := by
    rw [← coeff_X_mul,← hg,coeff_sub,coeff_C_of_ne_zero (by decide),sub_zero]
    exact hv
  have ee : (e.comp V).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_comp,← coeff_zero_eq_eval_zero,hb]
    exact fun h => hn (dvd_iff_isRoot.mpr h)
  have h : d.comp V = X^m * (G^m * e.comp V) := by
    change d = (X-C b)^m * e at he
    rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp,hg,mul_pow,mul_assoc]
  change (d.comp V).coeff m ≠ 0
  have cp := coeff_X_pow_mul (G^m * e.comp V) m 0
  rw [zero_add] at cp
  rw [h,cp]
  change constantCoeff (G^m * e.comp V) ≠ 0
  rw [map_mul,map_pow,constantCoeff_apply,g0,one_pow,one_mul]
  exact ee

/-- Local obstruction sufficient for both saddles and the exceptional
fixed point of the index-two field. We only need finitely many jets. -/
theorem Direction.exclude [CharZero K] {n l a b p q : K} {F : Bivar K}
    (dir : Direction n l a b) (hno : Avoid n l a b (-p*a+q*b))
    (hi : Irreducible F) (hd : F.natDegree ≠ 0)
    (hf : fieldOp n F = cofactor 0 p q * F) : False := by
  obtain ⟨A,B,d,hn,e⟩ := eliminatePartial hi hd
  let m := d.rootMultiplicity b
  obtain ⟨U,V,jet,hv⟩ := dir.jet m
  obtain ⟨f,g,_⟩ := jet.vanish hf hno
  have eq := congrArg (arc U V) e
  rw [map_add,map_mul,map_mul,arc_C] at eq
  have dd : X^(m+2) ∣ d.comp V := eq ▸
    dvd_add (dvd_mul_of_dvd_right f (arc U V A)) (dvd_mul_of_dvd_right g (arc U V B))
  exact compOrder hn jet.v0 hv (X_pow_dvd_iff.mp dd m (by omega))

end LaneEmden.Plane
