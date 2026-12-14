module

public import LaneEmden.Jet

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
noncomputable section
variable {K : Type*} [Field K]
variable {n l a b : K} {U V : K[X]} {d : ℕ}

/-- A fixed point, an eigenvector (x,1), and the denominators required
to follow this eigendirection to arbitrary finite order. -/
structure Direction (n l a b : K) : Prop where
  equ : a*(3-a-n*b)=0
  eqv : b*(a+b-1)=0
  tangent : ∃ x, (l - jac11 n a b)*x + n*a = 0 ∧ -b*x+(l-jac22 a b) = 0
  invert : ∀ i : ℕ, 2 ≤ i → charPolyAt n a b (l*i) ≠ 0

theorem Direction.start (h : Direction n l a b) :
    ∃ U V, FlowJet n l a b 2 U V ∧ V.coeff 1 = 1 := by
  have hu : arc (C a) (C b) (P n) = 0 := by
    rw [arcP,← map_mul,← map_sub,← map_sub,← map_mul,h.equ,map_zero]
  have hv : arc (C a) (C b) Q = 0 := by
    rw [arcQ,← map_add,← map_one (C : K →+* K[X]),← map_sub,← map_mul,h.eqv,map_zero]
  have h1 : FlowJet n l a b 1 (C a) (C b) := by
    refine ⟨coeff_C_zero,coeff_C_zero,?_,?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [hu]
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [hv]
  obtain ⟨x,hx,hy⟩ := h.tangent
  refine ⟨_,_,h1.patch (by decide) x 1 ?_ ?_,?_⟩
  · simpa [hu] using hx
  · simpa [hv] using hy
  · simp [bump]

theorem Direction.extendJet (h : Direction n l a b)
    (hjet : FlowJet n l a b d U V) (hd : 2 ≤ d) (hv : V.coeff 1 = 1) :
    ∃ U V, FlowJet n l a b (d+1) U V ∧ V.coeff 1 = 1 := by
  let r := (arc U V (P n)).coeff d - l*(d:K)*U.coeff d
  let t := (arc U V Q).coeff d - l*(d:K)*V.coeff d
  let z := l*(d:K)
  let det := charPolyAt n a b z
  have hn : det ≠ 0 := h.invert d hd
  let x := ((z-jac22 a b)*r - n*a*t) / det
  let y := (b*r + (z-jac11 n a b)*t) / det
  refine ⟨_,_,hjet.patch (by omega) x y ?_ ?_,?_⟩
  · change (z - jac11 n a b)*x + n*a*y = r
    unfold x y
    field_simp
    unfold det charPolyAt
    ring
  · change -b*x + (z - jac22 a b)*y = t
    unfold x y
    field_simp
    unfold det charPolyAt
    ring
  · rw [coeff_add,hv,bumpCoeff,ite_eq_right (by omega : 1 ≠ d),add_zero]

theorem Direction.jet (h : Direction n l a b) (m : ℕ) :
    ∃ U V, FlowJet n l a b (m+2) U V ∧ V.coeff 1 = 1 := by
  induction m with
  | zero => exact h.start
  | succ m ih =>
    obtain ⟨U,V,he,hv⟩ := ih
    exact h.extendJet he (by omega) hv

theorem FlowJet.chain (h : FlowJet n l a b d U V) (F : Bivar K) (i : ℕ) (hi : i < d) :
    l*(i:K)*(arc U V F).coeff i = (arc U V (fieldOp n F)).coeff i := by
  have u : X^d ∣ euler l U - arc U V (P n) := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [coeff_sub,eulerCoeff,h.eqU j hj,sub_self]
  have v : X^d ∣ euler l V - arc U V Q := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [coeff_sub,eulerCoeff,h.eqV j hj,sub_self]
  have e : X^d ∣ euler l (arc U V F) - arc U V (fieldOp n F) := by
    have step := dvd_add (dvd_mul_of_dvd_left u (arc U V (derivative F)))
      (dvd_mul_of_dvd_left v (arc U V (dv F)))
    convert step using 1
    simp only [euler,arc_chain,fieldParts,map_add,map_mul]
    ring
  have z := X_pow_dvd_iff.mp e i hi
  rwa [coeff_sub,eulerCoeff,sub_eq_zero] at z

end
end LaneEmden.Plane
