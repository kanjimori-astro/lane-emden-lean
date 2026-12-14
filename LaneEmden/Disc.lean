module

public import LaneEmden.Center

@[expose] public section

namespace LaneEmden.Plane
open Metric Filter
open scoped Topology
noncomputable section

/-- An analytic solution on a disc. The function may be extended arbitrarily
outside this disc. The complex power uses the branch about 1. -/
structure Central (n r : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) r)
  value : f 0 = 1
  slope : deriv f 0 = 0
  image : ∀ x ∈ ball (0:ℂ) r, f x ∈ ball (1:ℂ) 1
  ode : ∀ x ∈ ball (0:ℂ) r, x ≠ 0 →
    deriv (deriv f) x + 2 / x * deriv f x + f x ^ (n : ℂ) = 0

variable {n r : ℝ} {f : ℂ → ℂ} {a : ℂ}

theorem Central.slit (h : Central n r f) (ha : a ∈ ball (0:ℂ) r) :
    f a ∈ Complex.slitPlane := by
  have hb := h.image a ha
  rw [mem_ball,dist_eq_norm] at hb
  have he := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hb)).1
  rw [Complex.sub_re,Complex.one_re] at he
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))

theorem Central.power (h : Central n r f) :
    AnalyticOnNhd ℂ (fun z => f z ^ (n:ℂ)) (ball (0:ℂ) r) :=
  h.analytic.cpow analyticOnNhd_const (fun _ hx => h.slit hx)

theorem Central.powerDeriv (h : Central n r f) (ha : a ∈ ball (0:ℂ) r) :
    f a * deriv (fun z => f z ^ (n:ℂ)) a = (n:ℂ) * f a ^ (n:ℂ) * deriv f a := by
  have hz := Complex.slitPlane_ne_zero (h.slit ha)
  rw [((h.analytic a ha).differentiableAt.hasDerivAt.cpow_const (h.slit ha)).deriv,
    Complex.cpow_sub _ _ hz,Complex.cpow_one]
  field_simp

theorem Central.cleared (h : Central n r f) (ha : a ∈ ball (0:ℂ) r) :
    a * deriv (deriv f) a + 2 * deriv f a + a * f a ^ (n:ℂ) = 0 := by
  by_cases h0 : a = 0
  · simp [h0,h.slope]
  have he := h.ode a ha h0
  field_simp at he
  linear_combination he

/-- The obstruction is detected at zero, even when the given germ is at a. -/
theorem Central.nonstationary (h : Central n r f) (ha : a ∈ ball (0:ℂ) r) :
    ¬ ∀ᶠ x in 𝓝 a, ((n:ℂ)-1) * x * deriv f x + 2 * f x = 0 := by
  intro e
  have an : AnalyticOnNhd ℂ (fun x => ((n:ℂ)-1) * x * deriv f x + 2 * f x)
      (ball (0:ℂ) r) :=
    ((analyticOnNhd_const.mul analyticOnNhd_id).mul h.analytic.deriv).add
      (analyticOnNhd_const.mul h.analytic)
  have he := an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0))
    (convex_ball _ _).isPreconnected ha e (mem_ball_self h.pos)
  norm_num [h.value] at he

end
end LaneEmden.Plane
