module

public import LaneEmden.Conclusion
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric
open scoped Topology ComplexConjugate
noncomputable section
variable {n r : ℝ} {f : ℂ → ℂ}

theorem Central.reflect (h : Central n r f) : Central n r (fun z => f (-z)) := by
  have neg (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : -z ∈ ball (0:ℂ) r := by
    simpa [mem_ball_zero_iff] using hz
  refine ⟨h.pos,fun z hz => (h.analytic _ (neg z hz)).comp analyticAt_id.neg,
    by simpa using h.value,by simp [deriv_comp_neg,h.slope],
    fun z hz => h.image _ (neg z hz),?_⟩
  intro z hz hn
  have e := h.ode _ (neg z hz) (neg_ne_zero.mpr hn)
  have eq : deriv (fun z => f (-z)) = fun z => -deriv f (-z) :=
    funext (deriv_comp_neg f)
  rw [eq,deriv.fun_neg,deriv_comp_neg,neg_neg]
  simpa [div_neg] using e

theorem Central.even (h : Central n r f) {z : ℂ} (hz : z ∈ ball (0:ℂ) r) :
    f (-z) = f z :=
  h.reflect.uniqueOn h (by rwa [min_self])

theorem Central.oddDerivative (h : Central n r f) {k : ℕ} (hk : Odd k) :
    iteratedDeriv k f 0 = 0 := by
  have e := (h.reflect.uniqueGerm h).iteratedDeriv_eq k
  rw [iteratedDeriv_comp_neg,neg_zero,hk.neg_one_pow,smul_eq_mul,neg_one_mul] at e
  exact (mul_eq_zero.mp (show (2:ℂ) * iteratedDeriv k f 0 = 0 by
    linear_combination -e)).resolve_left (by norm_num)

/-- The branch of the power commutes with conjugation on the image disc. -/
theorem Central.conjugate (h : Central n r f) : Central n r (conj ∘ f ∘ conj) := by
  have mem (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : conj z ∈ ball (0:ℂ) r := by
    simpa [mem_ball_zero_iff] using hz
  have hd : DifferentiableOn ℂ (conj ∘ f ∘ conj) (ball (0:ℂ) r) := by
    intro z hz
    exact (differentiableAt_conj_conj_iff.mpr
      (h.analytic _ (mem z hz)).differentiableAt).differentiableWithinAt
  refine ⟨h.pos,hd.analyticOnNhd isOpen_ball,by simp [h.value],
    by simp [deriv_conj_conj,h.slope],?_,?_⟩
  · intro z hz
    have e := h.image _ (mem z hz)
    change conj (f (conj z)) ∈ ball (1:ℂ) 1
    rw [mem_ball_iff_norm,← map_one (conj : ℂ →+* ℂ),← map_sub,Complex.norm_conj]
    exact mem_ball_iff_norm.mp e
  · intro z hz hn
    have e := congrArg (conj : ℂ → ℂ) (h.ode _ (mem z hz) (by simpa using hn))
    rw [deriv_conj_conj,deriv_conj_conj]
    simp only [Function.comp_apply]
    rw [Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi (h.slit (mem z hz))),Complex.conj_ofReal]
    simpa only [map_add,map_mul,map_div₀,map_ofNat,map_zero,starRingEnd_self_apply] using e

theorem iteratedConjugate (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv k f ∘ conj := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih,deriv_conj_conj,iteratedDeriv_succ]

theorem Central.realDerivative (h : Central n r f) (k : ℕ) :
    conj (iteratedDeriv k f 0) = iteratedDeriv k f 0 := by
  have e := (h.conjugate.uniqueGerm h).iteratedDeriv_eq k
  rw [iteratedConjugate] at e
  simpa using e

/-- Explicit real coefficients for the convergent series on the whole disc. -/
def realCoeff (f : ℂ → ℂ) (k : ℕ) : ℝ :=
  (iteratedDeriv k f 0).re / (k.factorial:ℝ)

theorem Central.realSeries (h : Central n r f) {z : ℂ} (hz : z ∈ ball (0:ℂ) r) :
    HasSum (fun k : ℕ => (realCoeff f k : ℂ) * z^k) (f z) := by
  have e := Complex.hasSum_taylorSeries_on_ball h.analytic.differentiableOn hz
  convert e using 1
  funext k
  rw [realCoeff,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.conj_eq_iff_re.mp (h.realDerivative k),sub_zero,smul_eq_mul,smul_eq_mul]
  ring

end
end LaneEmden.Plane
