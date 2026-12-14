module

public import LaneEmden.Necessity

@[expose] public section

namespace LaneEmden.Plane
open Metric Filter
open scoped Topology
noncomputable section

abbrev Origin := MerGerm 0
abbrev delta := germDerivation 0
abbrev originMap := canonical 0
abbrev radiusVar := originMap.coord

def CenterValue (w : Origin) (c : ℂ) : Prop :=
  ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0), originMap.val hf = w ∧ f 0 = c

variable {u v : Origin} {b c : ℂ}

theorem CenterValue.mul (h : CenterValue u b) (k : CenterValue v c) :
    CenterValue (u*v) (b*c) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  obtain ⟨g,hg,rfl,rfl⟩ := k
  exact ⟨_,hf.mul hg,originMap.mul hf hg,rfl⟩

theorem CenterValue.add (h : CenterValue u b) (k : CenterValue v c) :
    CenterValue (u+v) (b+c) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  obtain ⟨g,hg,rfl,rfl⟩ := k
  exact ⟨_,hf.add hg,originMap.add hf hg,rfl⟩

theorem CenterValue.const (c : ℂ) : CenterValue (algebraMap ℂ Origin c) c :=
  ⟨_,analyticAt_const,originMap.constant c,rfl⟩

theorem CenterValue.nat (i : ℕ) : CenterValue (i:Origin) (i:ℂ) := by
  simpa using CenterValue.const (i:ℂ)

theorem CenterValue.pow (h : CenterValue u b) (i : ℕ) : CenterValue (u^i) (b^i) := by
  induction i with
  | zero => simpa using CenterValue.const 1
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem CenterValue.div (h : CenterValue u b) (k : CenterValue v c) (hc : c ≠ 0) :
    CenterValue (u/v) (b/c) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  obtain ⟨g,hg,rfl,rfl⟩ := k
  have hn : originMap.val hg ≠ 0 := fun e => hc ((originMap.zero hg).mp e).self_of_nhds
  refine ⟨_,hf.div hg hc,(eq_div_iff hn).mpr ?_,rfl⟩
  rw [← originMap.mul]
  apply (originMap.eq _ _).mpr
  filter_upwards [hg.continuousAt.eventually_ne hc] with z hz
  exact div_mul_cancel₀ _ hz

theorem radiusValue : CenterValue radiusVar 0 := ⟨_,analyticAt_id,rfl,rfl⟩

theorem CenterValue.identify (h : CenterValue u c) (hd : delta u = 0) :
    u = algebraMap ℂ Origin c := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  rw [originMap.deriv] at hd
  have h0 := (originMap.zero hf.deriv).mp hd
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and h0)
  rw [← originMap.constant]
  apply (originMap.eq _ _).mpr
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected
    (f := f) (fun x hx => (he hx).1.differentiableAt.differentiableWithinAt)
    (fun x hx => (he hx).2) hz (mem_ball_self hr)

theorem radiusDiff : delta radiusVar = 1 := originMap.coord_deriv

theorem radiusNe : radiusVar ≠ 0 := by
  intro e
  have h := radiusDiff
  rw [e,map_zero] at h
  exact zero_ne_one h

theorem Central.values {n r : ℝ} {f : ℂ → ℂ} (h : Central n r f)
    (ha : (0:ℂ) ∈ ball (0:ℂ) r) :
    CenterValue (originMap.val (h.analytic 0 ha)) 1 ∧
    CenterValue (delta (originMap.val (h.analytic 0 ha))) 0 := by
  exact ⟨⟨f,h.analytic 0 ha,rfl,h.value⟩,
    ⟨_,(h.analytic 0 ha).deriv,(originMap.deriv _).symm,h.slope⟩⟩

theorem Central.natEquation {n : ℕ} {r : ℝ} {f : ℂ → ℂ} (h : Central n r f)
    (ha : (0:ℂ) ∈ ball (0:ℂ) r) :
    let w := originMap.val (h.analytic 0 ha)
    radiusVar * delta (delta w) + 2 * delta w + radiusVar * w^n = 0 := by
  have e := (h.radial ha originMap).ode
  have hp : originMap.val (h.power 0 ha) = originMap.val (h.analytic 0 ha)^n := by
    have hpow (i : ℕ) : originMap.val ((h.analytic 0 ha).pow i) =
        originMap.val (h.analytic 0 ha)^i := by
      induction i with
      | zero =>
        rw [pow_zero (originMap.val (h.analytic 0 ha)),← map_one (algebraMap ℂ Origin),← originMap.constant]
        apply (originMap.eq _ _).mpr
        filter_upwards with z
        simp
      | succ i ih =>
        rw [pow_succ (originMap.val (h.analytic 0 ha)),← ih,← originMap.mul]
        apply (originMap.eq _ _).mpr
        filter_upwards with z
        simp [pow_succ]
    rw [← hpow]
    apply (originMap.eq _ _).mpr
    filter_upwards with z
    simp
  rw [hp] at e
  exact e

end
end LaneEmden.Plane
