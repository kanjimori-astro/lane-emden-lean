module

public import LaneEmden.Branches

@[expose] public section

namespace LaneEmden.Plane
open Filter
open scoped Topology
noncomputable section
variable {a : ℂ} {f g : ℂ → ℂ}

theorem mer_mul (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    mer (hf.mul hg) = mer hf * mer hg :=
  map_mul (algebraMap (hol a) (MerGerm a)) (germ hf) (germ hg)

theorem mer_add (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    mer (hf.add hg) = mer hf + mer hg :=
  map_add (algebraMap (hol a) (MerGerm a)) (germ hf) (germ hg)

theorem mer_dmul (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    mer (hf.mul hg).deriv = mer hf.deriv * mer hg + mer hf * mer hg.deriv := by
  rw [← mer_mul,← mer_mul,← mer_add]
  apply (merEq _ _).mpr
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z hx hy
  exact (hx.differentiableAt.hasDerivAt.mul hy.differentiableAt.hasDerivAt).deriv

theorem mer_dadd (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    mer (hf.add hg).deriv = mer hf.deriv + mer hg.deriv := by
  rw [← mer_add]
  apply (merEq _ _).mpr
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z hx hy
  exact (hx.differentiableAt.hasDerivAt.add hy.differentiableAt.hasDerivAt).deriv

theorem mer_rep (z : MerGerm a) : ∃ (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f a)
    (hg : AnalyticAt ℂ g a), mer hg ≠ 0 ∧ z * mer hg = mer hf := by
  obtain ⟨p,q,hq,e⟩ := IsFractionRing.div_surjective (hol a) z
  obtain ⟨f,hf,rfl⟩ := germ_rep p
  obtain ⟨g,hg,rfl⟩ := germ_rep q
  have hn : mer hg ≠ 0 := by
    exact fun eq => (mem_nonZeroDivisors_iff_ne_zero.mp hq)
      (IsFractionRing.injective (hol a) (MerGerm a) (eq.trans (map_zero _).symm))
  exact ⟨f,g,hf,hg,hn,((div_eq_iff hn).mp e).symm⟩

/-- The derivative of a fraction is independent of the two representatives.
We state the rule without division, so it also works with zero numerator. -/
theorem mer_diff_exists (z : MerGerm a) :
    ∃ d : MerGerm a, ∀ ⦃f g : ℂ → ℂ⦄ (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a),
      z * mer hg = mer hf → d * mer hg + z * mer hg.deriv = mer hf.deriv := by
  obtain ⟨p,q,hp,hq,hn,e⟩ := mer_rep z
  refine ⟨(mer hp.deriv - z * mer hq.deriv)/mer hq,?_⟩
  intro f g hf hg he
  have eq : mer (hp.mul hg) = mer (hf.mul hq) := by
    rw [mer_mul hp hg,mer_mul hf hq,← e,← he]
    ring
  have de := (merEq (hp.mul hg).deriv (hf.mul hq).deriv).mpr
    ((merEq (hp.mul hg) (hf.mul hq)).mp eq).deriv
  rw [mer_dmul hp hg,mer_dmul hf hq,← e,← he] at de
  field_simp
  linear_combination de

def merDiff (z : MerGerm a) : MerGerm a := Classical.choose (mer_diff_exists z)

theorem merDiff_rule {z : MerGerm a} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (he : z * mer hg = mer hf) :
    merDiff z * mer hg + z * mer hg.deriv = mer hf.deriv :=
  Classical.choose_spec (mer_diff_exists z) hf hg he

theorem merDiff_add (x y : MerGerm a) : merDiff (x+y) = merDiff x + merDiff y := by
  obtain ⟨p,q,hp,hq,nq,ex⟩ := mer_rep x
  obtain ⟨r,s,hr,hs,ns,ey⟩ := mer_rep y
  have e := merDiff_rule (z := x+y) ((hp.mul hs).add (hr.mul hq)) (hq.mul hs)
    (by rw [mer_add (hp.mul hs) (hr.mul hq),mer_mul hq hs,mer_mul hp hs,mer_mul hr hq,← ex,← ey]; ring)
  rw [mer_dadd (hp.mul hs) (hr.mul hq),mer_dmul hp hs,mer_dmul hr hq,
    mer_dmul hq hs,mer_mul hq hs,← ex,← ey,
    ← merDiff_rule hp hq ex,← merDiff_rule hr hs ey] at e
  apply mul_right_cancel₀ (mul_ne_zero nq ns)
  linear_combination e

theorem merDiff_mul (x y : MerGerm a) :
    merDiff (x*y) = x * merDiff y + y * merDiff x := by
  obtain ⟨p,q,hp,hq,nq,ex⟩ := mer_rep x
  obtain ⟨r,s,hr,hs,ns,ey⟩ := mer_rep y
  have e := merDiff_rule (z := x*y) (hp.mul hr) (hq.mul hs)
    (by rw [mer_mul hq hs,mer_mul hp hr,← ex,← ey]; ring)
  rw [mer_dmul hq hs,mer_dmul hp hr,mer_mul hq hs,← ex,← ey,
    ← merDiff_rule hp hq ex,← merDiff_rule hr hs ey] at e
  apply mul_right_cancel₀ (mul_ne_zero nq ns)
  linear_combination e

end
end LaneEmden.Plane
