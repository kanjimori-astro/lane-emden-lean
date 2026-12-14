module

public import LaneEmden.Orbit
public import LaneEmden.Explicit

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {n : K} {F G : Bivar K}

theorem fieldMul (n : K) (F G : Bivar K) :
    fieldOp n (F*G) = fieldOp n F * G + F * fieldOp n G := by
  simp only [fieldParts,derivative_mul,dv_mul]
  ring

theorem fieldPower (n : K) (F : Bivar K) (i : ℕ) :
    fieldOp n (F^(i+1)) = ((i: Bivar K)+1)*F^i * fieldOp n F := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,fieldMul,ih,pow_succ,Nat.cast_succ]
    ring

variable [CharZero K]

theorem invariantFactor (h : F ∣ fieldOp n F) (hn : F ≠ 0)
    (hg : Irreducible G) (hd : G ∣ F) : G ∣ fieldOp n G := by
  obtain ⟨i,A,hA,eq⟩ := WfDvdMonoid.max_power_factor hn hg
  cases i with
  | zero => exact False.elim (hA (by simpa [eq] using hd))
  | succ i =>
    obtain ⟨H,hH⟩ := h
    rw [eq,fieldMul,fieldPower,pow_succ] at hH
    have e : ((i:Bivar K)+1) * (fieldOp n G * A) = G*(A*H - fieldOp n A) := by
      apply mul_left_cancel₀ (pow_ne_zero i hg.ne_zero)
      linear_combination hH
    have unit : IsUnit ((i:Bivar K)+1) := by
      have hn' : (i:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      simpa using (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn')))
    have d : G ∣ fieldOp n G * A := unit.dvd_mul_left.mp ⟨_,e⟩
    exact (hg.prime.dvd_or_dvd d).resolve_right hA

def mono (c : K) (i j : ℕ) : Bivar K := C (C c) * X^i * (C X)^j
def weight (n : K) (i j : ℕ) : Bivar K :=
  C (C (i:K)) * (C (C 3) - X - C (C n)*C X) + C (C (j:K)) * (X+C X-1)

omit [CharZero K] in
theorem unitConstant (hf : IsUnit F) : ∃ c : K, c ≠ 0 ∧ F = C (C c) := by
  obtain ⟨f,hf₁,rfl⟩ := Polynomial.isUnit_iff.mp hf
  obtain ⟨c,hc,rfl⟩ := Polynomial.isUnit_iff.mp hf₁
  exact ⟨c,hc.ne_zero,rfl⟩

omit [CharZero K] in
theorem monoField (n c : K) (i j : ℕ) :
    fieldOp n (mono c i j) = weight n i j * mono c i j := by
  have pow (Y H : Bivar K) (e : fieldOp n Y = H*Y) (d : ℕ) :
      fieldOp n (Y^d) = C (C (d:K)) * H * Y^d := by
    cases d with
    | zero =>
      have h : fieldOp n (1 : Bivar K) = 0 := by
        have dv1 : dv (1 : Bivar K) = 0 := by simpa using dv_C (1:K[X])
        rw [fieldParts,derivative_one,dv1,mul_zero,mul_zero,zero_add]
      simp [h]
    | succ d =>
      rw [fieldPower,e,pow_succ]
      rw [map_natCast,map_natCast,Nat.cast_succ]
      ring
  have hx : fieldOp n X = (C (C 3) - X - C (C n)*C X)*X := by
    rw [fieldParts,derivative_X,dv_X,mul_zero,add_zero,mul_one,P,mul_comm]
  have hy : fieldOp n (C X) = (X+C X-1)*C X := by
    rw [fieldParts,derivative_C,dv_C,derivative_X,map_one,mul_zero,zero_add,mul_one,Q,mul_comm]
  have hc : fieldOp n (C (C c)) = 0 := by
    rw [fieldParts,derivative_C,dv_C,derivative_C,map_zero,mul_zero,mul_zero,add_zero]
  rw [mono,fieldMul,fieldMul,pow _ _ hx,pow _ _ hy,hc,weight]
  ring

theorem invariantMono [IsAlgClosed K] (hn : n ≠ 0) (ho : n ≠ 1) (hf : n ≠ 5)
    (hz : F ≠ 0) (h : F ∣ fieldOp n F) :
    ∃ (c : K) (i j : ℕ), c ≠ 0 ∧ F = mono c i j := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hz rfl)
  | unit f hu =>
    obtain ⟨c,hc,rfl⟩ := unitConstant hu
    exact ⟨c,0,0,hc,by simp [mono]⟩
  | mul f g hfn hg ih =>
    have dg := invariantFactor h hz hg (dvd_mul_right g f)
    have df : f ∣ fieldOp n f := by
      obtain ⟨B,e⟩ := h
      obtain ⟨A,d⟩ := dg
      rw [fieldMul,d] at e
      refine ⟨B-A,?_⟩
      apply mul_left_cancel₀ hg.ne_zero
      linear_combination e
    obtain ⟨c,i,j,hc,rfl⟩ := ih hfn df
    rcases classification hn ho hf hg dg with ⟨u,eu⟩ | ⟨u,eu⟩
    · obtain ⟨d,hd,ed⟩ := unitConstant u.isUnit
      refine ⟨d*c,i+1,j,mul_ne_zero hd hc,?_⟩
      rw [← eu,ed,mono,mono,pow_succ,map_mul,map_mul]
      ring
    · obtain ⟨d,hd,ed⟩ := unitConstant u.isUnit
      refine ⟨d*c,i,j+1,mul_ne_zero hd hc,?_⟩
      rw [← eu,ed,mono,mono,pow_succ,map_mul,map_mul]
      ring

end
end LaneEmden.Plane
