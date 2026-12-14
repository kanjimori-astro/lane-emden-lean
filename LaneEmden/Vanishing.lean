module

public import LaneEmden.BuildJet

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
noncomputable section
variable {K : Type*} [Field K]
variable {n l a b p q : K} {U V : K[X]} {d : ℕ} {F : Bivar K}

/-- Conditions excluding weights of order zero and one along the chosen jet. -/
structure Avoid (n l a b h : K) : Prop where
  value : ∀ i : ℕ, l*i ≠ h
  grad : ∀ i : ℕ, charPolyAt n a b (h - l*i) ≠ 0

theorem coeffAtOrder (A : K[X]) {B : K[X]} {i : ℕ} (h : X^i ∣ B) :
    (A*B).coeff i = A.coeff 0 * B.coeff i := by
  obtain ⟨B,rfl⟩ := h
  rw [mul_left_comm A]
  have e (G : K[X]) : (X^i * G).coeff i = G.coeff 0 := by
    simpa using coeff_X_pow_mul G i 0
  rw [e,e]
  exact map_mul constantCoeff A B

private theorem pointData (h : FlowJet n l a b d U V) (p q : K) :
    (arc U V (cofactor 0 p q)).coeff 0 = -p*a+q*b ∧
    (arc U V (derivative (P n))).coeff 0 = jac11 n a b ∧
    (arc U V (derivative Q)).coeff 0 = b ∧
    (arc U V (dv (P n))).coeff 0 = -(n*a) ∧
    (arc U V (dv Q)).coeff 0 = jac22 a b := by
  have hv1 : dv (1 : Bivar K) = 0 := by simpa using dv_C (1 : K[X])
  have mul (E G : K[X]) : (E*G).coeff 0 = E.coeff 0 * G.coeff 0 := map_mul constantCoeff E G
  simp only [cofactor,P,Q,dv_mul,dv_X,dv_C,dv_sub,dv_add,hv1,derivative_mul,
    derivative_X,derivative_C,derivative_one,
    map_add,map_sub,map_mul,map_zero,map_one,arc_X,arc_C,C_comp,X_comp,
    coeff_add,coeff_sub,mul,coeff_C_zero,h.u0,h.v0,jac11,jac22]
  simp
  repeat' first | constructor | ring

private theorem nonsingular {z r x y : K}
    (hd : charPolyAt n a b (r-z) ≠ 0)
    (hx : z*x = (r - jac11 n a b)*x - b*y)
    (hy : z*y = (r - jac22 a b)*y - -(n*a)*x) : x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show charPolyAt n a b (r-z)*x = 0 from ?_)).resolve_left hd
    unfold charPolyAt
    linear_combination (z - r + jac22 a b)*hx - b*hy
  · apply (mul_eq_zero.mp (show charPolyAt n a b (r-z)*y = 0 from ?_)).resolve_left hd
    unfold charPolyAt
    linear_combination (z - r + jac11 n a b)*hy + n*a*hx

theorem FlowJet.vanish (h : FlowJet n l a b d U V)
    (hf : fieldOp n F = cofactor 0 p q * F)
    (hno : Avoid n l a b (-p*a+q*b)) :
    X^d ∣ arc U V F ∧ X^d ∣ arc U V (derivative F) ∧ X^d ∣ arc U V (dv F) := by
  obtain ⟨h0,h11,h21,h12,h22⟩ := pointData h p q
  have vanish (i : ℕ) (hi : i < d) :
      (arc U V F).coeff i = 0 ∧ (arc U V (derivative F)).coeff i = 0 ∧
        (arc U V (dv F)).coeff i = 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have f : X^i ∣ arc U V F :=
        X_pow_dvd_iff.mpr fun j hj => (ih j hj (by omega)).1
      have u : X^i ∣ arc U V (derivative F) :=
        X_pow_dvd_iff.mpr fun j hj => (ih j hj (by omega)).2.1
      have v : X^i ∣ arc U V (dv F) :=
        X_pow_dvd_iff.mpr fun j hj => (ih j hj (by omega)).2.2
      have e := h.chain F i hi
      rw [hf,map_mul,coeffAtOrder _ f,h0] at e
      have z : (arc U V F).coeff i = 0 :=
        (mul_eq_zero.mp (by rw [sub_mul, e, sub_self] :
          (l*i - (-p*a+q*b)) * (arc U V F).coeff i = 0)).resolve_left
            (sub_ne_zero.mpr (hno.value i))
      have eu := h.chain (derivative F) i hi
      have ev := h.chain (dv F) i hi
      rw [gradU hf,map_sub,map_add,map_mul,map_mul,map_mul,coeff_sub,coeff_add,
        coeffAtOrder _ f,coeffAtOrder _ u,coeffAtOrder _ v,map_sub,coeff_sub,
        h0,h11,h21,z,mul_zero,zero_add] at eu
      rw [gradV hf,map_sub,map_add,map_mul,map_mul,map_mul,coeff_sub,coeff_add,
        coeffAtOrder _ f,coeffAtOrder _ v,coeffAtOrder _ u,map_sub,coeff_sub,
        h0,h22,h12,z,mul_zero,zero_add] at ev
      exact ⟨z,nonsingular (hno.grad i) eu ev⟩
  exact ⟨X_pow_dvd_iff.mpr (fun i hi => (vanish i hi).1),
    X_pow_dvd_iff.mpr (fun i hi => (vanish i hi).2.1),
    X_pow_dvd_iff.mpr (fun i hi => (vanish i hi).2.2)⟩

end
end LaneEmden.Plane
