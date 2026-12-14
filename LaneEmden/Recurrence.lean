module

public import LaneEmden.Existence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric
open scoped Topology
noncomputable section
variable {f : ℂ → ℂ} {n r : ℝ} {z : ℂ}

theorem analyticIterate (h : AnalyticAt ℂ f z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Leibniz' rule with the coordinate as the first factor. -/
theorem radialIterate (h : AnalyticAt ℂ f z) (k : ℕ) :
    iteratedDeriv (k+1) (radialProduct f) z =
      ((k:ℂ)+1) * iteratedDeriv k f z + z * iteratedDeriv (k+1) f z := by
  induction k generalizing z with
  | zero => simpa using (radialFirst h).deriv
  | succ k ih =>
    have eq : iteratedDeriv (k+1) (radialProduct f) =ᶠ[𝓝 z]
        ((fun w => ((k:ℂ)+1) * iteratedDeriv k f w) + radialProduct (iteratedDeriv (k+1) f)) := by
      filter_upwards [h.eventually_analyticAt] with w hw
      exact ih hw
    have d := ((analyticIterate h k).differentiableAt.hasDerivAt.const_mul ((k:ℂ)+1)).add
      (radialFirst (analyticIterate h (k+1)))
    rw [iteratedDeriv_succ,eq.deriv_eq,d.deriv,Nat.cast_succ]
    simp only [iteratedDeriv_succ]
    ring

theorem radialIterateZero (h : AnalyticAt ℂ f 0) (k : ℕ) :
    iteratedDeriv (k+1) (radialProduct f) 0 = ((k:ℂ)+1) * iteratedDeriv k f 0 := by
  rw [radialIterate h,zero_mul,add_zero]

/-- The recurrence for the derivatives, before division by factorials. -/
theorem Central.recurrence (h : Central n r f) (k : ℕ) :
    ((k:ℂ)+3) * iteratedDeriv (k+2) f 0 =
      -(((k:ℂ)+1) * iteratedDeriv k (profilePower n f) 0) := by
  have hi := h.integral le_rfl
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self h.pos
  have eq : deriv (deriv (radialProduct f)) =ᶠ[𝓝 0] -radialProduct (profilePower n f) := by
    filter_upwards [ball_mem_nhds (0:ℂ) h.pos] with w hw
    exact (hi.second w hw).deriv
  have e := eq.iteratedDeriv_eq (k+1)
  rw [← iteratedDeriv_succ',← iteratedDeriv_succ',iteratedDeriv_neg,
    radialIterateZero (h.analytic _ h0),radialIterateZero (show
      AnalyticAt ℂ (profilePower n f) 0 from h.power _ h0)] at e
  push_cast at e
  linear_combination e

theorem Central.second (h : Central n r f) : iteratedDeriv 2 f 0 = -1/3 := by
  have e := h.recurrence 0
  norm_num [profilePower,h.value] at e
  linear_combination e / 3

theorem Central.powerSecond (h : Central n r f) :
    iteratedDeriv 2 (profilePower n f) 0 = (n:ℂ) * iteratedDeriv 2 f 0 := by
  let p := profilePower n f
  have a := h.analytic 0 (mem_ball_self h.pos)
  have b : AnalyticAt ℂ p 0 := h.power 0 (mem_ball_self h.pos)
  have b0 : p 0 = 1 := by simp [p,profilePower,h.value]
  have eq : f * deriv p =ᶠ[𝓝 0] ((fun z => (n:ℂ)*p z) * deriv f) := by
    filter_upwards [ball_mem_nhds (0:ℂ) h.pos] with w hw
    exact h.powerDeriv hw
  have dl := a.differentiableAt.hasDerivAt.mul b.deriv.differentiableAt.hasDerivAt
  have dr := (b.differentiableAt.hasDerivAt.const_mul (n:ℂ)).mul
    a.deriv.differentiableAt.hasDerivAt
  have e := eq.deriv_eq
  rw [dl.deriv,dr.deriv,h.slope,h.value,b0] at e
  change iteratedDeriv 2 p 0 = _
  simpa [iteratedDeriv_succ] using e

theorem Central.fourth (h : Central n r f) : iteratedDeriv 4 f 0 = (n:ℂ)/5 := by
  have e := h.recurrence 2
  rw [h.powerSecond,h.second] at e
  norm_num at e
  linear_combination e / 5

end
end LaneEmden.Plane
