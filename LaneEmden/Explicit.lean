module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Selected real-variable and algebraic results for the Lane–Emden equation.
The nonexistence of Liouvillian central germs is outside the scope of this file.
-/
namespace LaneEmden
noncomputable section

/-- The ODE on positive radii, with both central conditions and a real-analytic germ. -/
def CentralModel (n : ℕ) (f : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ f 0 ∧ f 0 = 1 ∧ HasDerivAt f 0 0 ∧
    ∀ x : ℝ, 0 < x → deriv (deriv f) x + 2 / x * deriv f x + f x ^ n = 0

private theorem divide_radius {x A B C : ℝ} (hx : 0 < x)
    (h : x * A + 2 * B + x * C = 0) : A + 2 / x * B + C = 0 := by
  field_simp [ne_of_gt hx]
  linarith

def zeroModel (x : ℝ) : ℝ := 1 - x ^ 2 / 6

private theorem zero_slope (x : ℝ) : HasDerivAt zeroModel (-x / 3) x := by
  have h := (((hasDerivAt_id x).pow 2).div_const 6).const_sub 1
  change HasDerivAt zeroModel (-(2 * x ^ 1 * 1 / 6)) x at h
  convert h using 1
  ring

theorem zero_solves : CentralModel 0 zeroModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold zeroModel; fun_prop
  · norm_num [zeroModel]
  · simpa using zero_slope 0
  · intro x hx
    have h1 : deriv zeroModel = fun t => -t / 3 := funext fun t => (zero_slope t).deriv
    have h2 := ((hasDerivAt_id x).neg.div_const 3).deriv
    apply divide_radius hx
    rw [h1]
    change x * deriv (fun t : ℝ => -t / 3) x + 2 * (-x / 3) + x * zeroModel x ^ 0 = 0
    change deriv (fun t : ℝ => -t / 3) x = -1 / 3 at h2
    rw [h2]; ring

/-- The removable extension of sin(x)/x via the analytic divided difference. -/
def oneModel : ℝ → ℝ := dslope Real.sin 0

theorem one_off_zero {x : ℝ} (hx : x ≠ 0) : oneModel x = Real.sin x / x := by
  simp [oneModel, dslope_of_ne _ hx, slope_def_field]

private theorem one_analytic (x : ℝ) : AnalyticAt ℝ oneModel x :=
  (Real.analyticAt_sin (x := x)).dslope 0

private theorem one_product : (fun x : ℝ => x * oneModel x) = Real.sin := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · rw [one_off_zero hx]; field_simp

private theorem one_balance (x : ℝ) :
    x * deriv (deriv oneModel) x + 2 * deriv oneModel x + x * oneModel x = 0 := by
  have hs (t : ℝ) := (one_analytic t).differentiableAt.hasDerivAt
  have hfirst (t : ℝ) : oneModel t + t * deriv oneModel t = Real.cos t := by
    have h := (hasDerivAt_id t).mul (hs t)
    change HasDerivAt (fun u : ℝ => u * oneModel u) _ t at h
    rw [one_product] at h
    simpa [Real.deriv_sin] using h.deriv.symm
  have h := (hs x).add ((hasDerivAt_id x).mul (one_analytic x).deriv.differentiableAt.hasDerivAt)
  change HasDerivAt (fun t : ℝ => oneModel t + t * deriv oneModel t) _ x at h
  rw [funext hfirst] at h
  have hh := h.deriv
  rw [Real.deriv_cos] at hh
  have heq := congrFun one_product x
  change x * oneModel x = Real.sin x at heq
  simp only [id_eq] at hh
  linarith

theorem one_solves : CentralModel 1 oneModel := by
  refine ⟨one_analytic 0, ?_, ?_, ?_⟩
  · simp [oneModel, dslope_same, Real.deriv_sin]
  · have h := one_balance 0
    have hh : 2 * deriv oneModel 0 = 0 := by simpa using h
    have hz : deriv oneModel 0 = 0 := by linarith
    simpa [hz] using (one_analytic 0).differentiableAt.hasDerivAt
  · intro x hx
    apply divide_radius hx
    simpa using one_balance x

/-- The positive reciprocal square root. -/
def fiveModel (x : ℝ) : ℝ := (Real.sqrt (1 + x ^ 2 / 3))⁻¹

private theorem radicand_pos (x : ℝ) : 0 < 1 + x ^ 2 / 3 := by positivity

private theorem five_slope (x : ℝ) :
    HasDerivAt fiveModel (-x / 3 * fiveModel x ^ 3) x := by
  have ha := radicand_pos x
  have hs := Real.sqrt_pos.2 ha
  have hp := (((hasDerivAt_id x).pow 2).div_const 3).const_add 1
  have hd := (hp.sqrt ha.ne').inv hs.ne'
  let r := Real.sqrt (1 + x ^ 2 / 3)
  change HasDerivAt fiveModel (-(2 * x ^ 1 * 1 / 3 / (2*r)) / r^2) x at hd
  convert hd using 1
  change -x / 3 * (r⁻¹)^3 = _
  field_simp [show r ≠ 0 from hs.ne']

private theorem five_identity (x : ℝ) : fiveModel x ^ 2 * (1 + x ^ 2 / 3) = 1 := by
  have ha := radicand_pos x
  have h := Real.sq_sqrt ha.le
  let r := Real.sqrt (1 + x ^ 2 / 3)
  change (r⁻¹)^2 * (1 + x^2/3) = 1
  calc
    _ = (r⁻¹)^2 * r^2 := congrArg (fun s : ℝ => (r⁻¹)^2 * s) h.symm
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (show r ≠ 0 from (Real.sqrt_pos.2 ha).ne'), one_pow]

theorem five_solves : CentralModel 5 fiveModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have eqExp : fiveModel = fun t : ℝ => (Real.exp (Real.log (1+t^2/3) * (1/2)))⁻¹ := by
      funext t
      unfold fiveModel
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (radicand_pos t)]
    rw [eqExp]
    fun_prop (disch := norm_num)
  · norm_num [fiveModel]
  · simpa using five_slope 0
  · intro x hx
    apply divide_radius hx
    have h1 : deriv fiveModel = fun t => -t / 3 * fiveModel t ^ 3 :=
      funext fun t => (five_slope t).deriv
    have h2 := (((hasDerivAt_id x).neg.div_const 3).mul ((five_slope x).pow 3)).deriv
    rw [h1]
    change x * deriv (fun t : ℝ => -t / 3 * fiveModel t ^ 3) x +
      2 * (-x / 3 * fiveModel x ^ 3) + x * fiveModel x ^ 5 = 0
    change deriv (fun t : ℝ => -t / 3 * fiveModel t ^ 3) x =
      -1/3 * fiveModel x ^ 3 + (-x/3)*(3 * fiveModel x ^ 2 * (-x/3 * fiveModel x ^ 3)) at h2
    rw [h2]
    linear_combination x * fiveModel x ^ 3 * (five_identity x)

/-- Homology variables as functions of ordinary (not logarithmic) radius. -/
def massSlope (n : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := -x * (f x)^n / deriv f x
def profileSlope (f : ℝ → ℝ) (x : ℝ) : ℝ := -x * deriv f x / f x

/-- The real-index ODE implies the two equations in logarithmic radius. -/
theorem homology_equations (n : ℝ) (f : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) (hp : 0 < f x) (hnz : deriv f x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (hd : DifferentiableAt ℝ (deriv f) x)
    (he : deriv (deriv f) x + 2/x*deriv f x + (f x)^n = 0) :
    x * deriv (massSlope n f) x = massSlope n f x * (3 - massSlope n f x - n*profileSlope f x) ∧
    x * deriv (profileSlope f) x = profileSlope f x * (massSlope n f x + profileSlope f x - 1) := by
  have hpow := hf.hasDerivAt.rpow_const (p := n) (Or.inl hp.ne')
  have hu := (((hasDerivAt_id x).neg.mul hpow).div hd.hasDerivAt hnz).deriv
  have hv := (((hasDerivAt_id x).neg.mul hd.hasDerivAt).div hf.hasDerivAt hp.ne').deriv
  change deriv (massSlope n f) x = _ at hu
  change deriv (profileSlope f) x = _ at hv
  have hdd : deriv (deriv f) x = -(2/x*deriv f x + (f x)^n) := by linarith
  constructor
  · rw [hu]
    unfold massSlope profileSlope
    simp only [Pi.mul_apply, Pi.neg_apply, id_eq, hdd, Real.rpow_sub hp, Real.rpow_one]
    field_simp [hx.ne', hp.ne', hnz]
    ring
  · rw [hv]
    unfold massSlope profileSlope
    simp only [Pi.mul_apply, Pi.neg_apply, id_eq, hdd]
    field_simp [hx.ne', hp.ne', hnz]
    ring

/-- Cofactor identity for the straight line at index five. -/
theorem invariant_line_five (u v : ℝ) :
    u * (3-u-5*v) + 3*v*(u+v-1) = (v-u)*(u+3*v-3) := by ring

/-- If the monomial cofactor is constant on the plane and n ≠ 1,
its exponents vanish. The orbit-to-plane reduction is a separate step. -/
theorem constant_cofactor {K : Type*} [Field K] (n a b c : K) (hn : n ≠ 1)
    (h : ∀ u v : K, a*(3-u-n*v) + b*(u+v-1) = c) : a = 0 ∧ b = 0 := by
  have h0 := h 0 0
  have hx := h 1 0
  have hy := h 0 1
  have hab : b = a := by linear_combination hx - h0
  have hz : (n-1)*a = 0 := by linear_combination -hy + hx
  have ha : a = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
  exact ⟨ha, hab.trans ha⟩

end
end LaneEmden
