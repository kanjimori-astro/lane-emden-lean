module

public import LaneEmden.Iteration
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric
open scoped Topology
noncomputable section
variable {f g p q : ℂ → ℂ} {z : ℂ} {r : ℝ}

def radialProduct (f : ℂ → ℂ) (z : ℂ) := z * f z

theorem radialFirst (h : AnalyticAt ℂ f z) :
    HasDerivAt (radialProduct f) (f z + z * deriv f z) z := by
  have d := (hasDerivAt_id z).mul h.differentiableAt.hasDerivAt
  rw [one_mul] at d
  exact d

theorem radialSecond (h : AnalyticAt ℂ f z) :
    HasDerivAt (deriv (radialProduct f)) (z * deriv (deriv f) z + 2 * deriv f z) z := by
  have e : deriv (radialProduct f) =ᶠ[𝓝 z] (f + radialProduct (deriv f)) := by
    filter_upwards [h.eventually_analyticAt] with x hx
    exact (radialFirst hx).deriv
  rw [show z * deriv (deriv f) z + 2 * deriv f z =
    deriv f z + (deriv f z + z * deriv (deriv f) z) by ring]
  exact (h.differentiableAt.hasDerivAt.add (radialFirst h.deriv)).congr_of_eventuallyEq e

/-- The regularized inverse of the radial differential operator.
The output g is normalized by g(0)=1. The input p will be f^n. -/
structure RadialIntegral (r : ℝ) (p g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball (0:ℂ) r)
  value : g 0 = 1
  second : ∀ z ∈ ball (0:ℂ) r, HasDerivAt (deriv (radialProduct g)) (-(z * p z)) z

theorem radialIntegral_exists (hr : 0 < r) (hp : AnalyticOnNhd ℂ p (ball (0:ℂ) r)) :
    ∃ g, RadialIntegral r p g := by
  have hs : DifferentiableOn ℂ (fun z => -(z * p z)) (ball (0:ℂ) r) :=
    (analyticOnNhd_id.mul hp).neg.differentiableOn
  obtain ⟨v,hv,dv⟩ := hs.isExactOn_ball.with_val_at 0 1
  have hv' : DifferentiableOn ℂ v (ball (0:ℂ) r) :=
    fun z hz => (dv z hz).differentiableAt.differentiableWithinAt
  obtain ⟨y,hy,dy⟩ := hv'.isExactOn_ball.with_val_at 0 0
  have hy' : DifferentiableOn ℂ y (ball (0:ℂ) r) :=
    fun z hz => (dy z hz).differentiableAt.differentiableWithinAt
  have eq : radialProduct (dslope y 0) = y := by
    funext z
    simpa only [radialProduct,sub_zero,hy,smul_eq_mul] using sub_smul_dslope y 0 z
  refine ⟨dslope y 0,(hy'.analyticOnNhd isOpen_ball).dslope 0,?_,?_⟩
  · rw [dslope_same,(dy 0 (mem_ball_self hr)).deriv,hv]
  · intro z hz
    rw [eq]
    apply (dv z hz).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (dy w hw).deriv

theorem radialIntegral_one (r : ℝ) : RadialIntegral r (fun _ => 0) (fun _ => 1) := by
  refine ⟨analyticOnNhd_const,rfl,?_⟩
  intro z _
  simpa using radialSecond (analyticAt_const (v := (1:ℂ)) (x := z) (𝕜 := ℂ))

theorem RadialIntegral.equation (h : RadialIntegral r p g) (hz : z ∈ ball (0:ℂ) r) :
    z * deriv (deriv g) z + 2 * deriv g z = -(z * p z) :=
  (radialSecond (h.analytic z hz)).unique (h.second z hz)

theorem RadialIntegral.estimate (hr : 0 < r) (h : RadialIntegral r p f)
    (k : RadialIntegral r q g) {A : ℝ} (ha : 0 ≤ A)
    (hb : WithinBound (ball (0:ℂ) r) p q A) :
    WithinBound (ball (0:ℂ) r) f g (r * (r * A)) := by
  let v := deriv (radialProduct f) - deriv (radialProduct g)
  let y := radialProduct f - radialProduct g
  have hv (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : HasDerivAt v (-(z*p z) - -(z*q z)) z :=
    (h.second z hz).sub (k.second z hz)
  have hy (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : HasDerivAt y (v z) z :=
    (radialFirst (h.analytic z hz)).differentiableAt.hasDerivAt.sub
      (radialFirst (k.analytic z hz)).differentiableAt.hasDerivAt
  have v0 : v 0 = 0 := by
    change deriv (radialProduct f) 0 - deriv (radialProduct g) 0 = 0
    rw [(radialFirst (h.analytic 0 (mem_ball_self hr))).deriv,
      (radialFirst (k.analytic 0 (mem_ball_self hr))).deriv,h.value,k.value]
    ring
  have y0 : y 0 = 0 := by simp [y,radialProduct]
  have bound (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : ‖deriv v z‖ ≤ r*A := by
    rw [(hv z hz).deriv,show -(z*p z) - -(z*q z) = -(z*(p z-q z)) by ring,
      norm_neg,norm_mul]
    exact mul_le_mul (mem_ball_zero_iff.mp hz).le (by simpa [dist_eq_norm] using hb z hz)
      (norm_nonneg _) hr.le
  have bound' (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : ‖deriv y z‖ ≤ r*(r*A) := by
    have e := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hv w hw).differentiableAt) bound (mem_ball_self hr) hz
    rw [v0,sub_zero,sub_zero] at e
    rw [(hy z hz).deriv,mul_comm r (r*A)]
    exact e.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (by positivity))
  intro z hz
  by_cases z0 : z = 0
  · rw [z0,h.value,k.value,dist_self]
    positivity
  have e := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hy w hw).differentiableAt) bound' (mem_ball_self hr) hz
  rw [y0,sub_zero,sub_zero,show y z = z*(f z-g z) by simp [y,radialProduct,mul_sub],
    norm_mul,mul_comm ‖z‖] at e
  rw [dist_eq_norm]
  exact le_of_mul_le_mul_right e (norm_pos_iff.mpr z0)

end
end LaneEmden.Plane
