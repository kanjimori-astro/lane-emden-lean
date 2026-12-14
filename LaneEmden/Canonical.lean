module

public import LaneEmden.Quotients

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric IntermediateField
open scoped Topology
noncomputable section
variable {a : ℂ} {f : ℂ → ℂ}

def constMer (a : ℂ) : ℂ →+* MerGerm a where
  toFun c := mer (analyticAt_const (x := a) (v := c))
  map_zero' := map_zero (algebraMap (hol a) (MerGerm a))
  map_one' := map_one (algebraMap (hol a) (MerGerm a))
  map_add' c d := mer_add (analyticAt_const (v := c)) (analyticAt_const (v := d))
  map_mul' c d := mer_mul (analyticAt_const (v := c)) (analyticAt_const (v := d))

instance merAlgebra (a : ℂ) : Algebra ℂ (MerGerm a) := (constMer a).toAlgebra

instance merCharZero (a : ℂ) : CharZero (MerGerm a) where
  cast_injective := by
    intro i j e
    apply Nat.cast_injective (R := ℂ)
    apply (constMer a).injective
    rw [map_natCast,map_natCast,e]

theorem mer_dconst (a c : ℂ) :
    mer (analyticAt_const (x := a) (v := c) (𝕜 := ℂ)).deriv = 0 := by
  have h := (merEq (analyticAt_const (x := a) (v := c) (𝕜 := ℂ)).deriv
    (analyticAt_const (v := 0))).mpr (by filter_upwards with z; simp)
  exact h.trans (map_zero (algebraMap (hol a) (MerGerm a)))

theorem merDiff_hol (hf : AnalyticAt ℂ f a) : merDiff (mer hf) = mer hf.deriv := by
  have h1 : mer (analyticAt_const (v := 1) (x := a)) = 1 :=
    map_one (algebraMap (hol a) (MerGerm a))
  have he := merDiff_rule (z := mer hf) hf (analyticAt_const (v := 1)) (by rw [h1,mul_one])
  rw [h1,mer_dconst,mul_one,mul_zero,add_zero] at he
  exact he

def germDerivation (a : ℂ) : Derivation ℂ (MerGerm a) (MerGerm a) :=
  Derivation.mk' {
    toFun := merDiff
    map_add' := merDiff_add
    map_smul' := by
      intro c z
      change merDiff (c • z) = c • merDiff z
      rw [Algebra.smul_def,Algebra.smul_def,merDiff_mul]
      have e : merDiff (algebraMap ℂ (MerGerm a) c) = 0 :=
        (merDiff_hol (analyticAt_const (x := a) (v := c))).trans (mer_dconst a c)
      rw [e,mul_zero,add_zero]
  } (fun x y => merDiff_mul x y)

/-- The canonical differential field really exists. It is the minimal
case of the extensions quantified over in the necessity theorem. -/
def canonical (a : ℂ) : GermExtension a (germDerivation a) where
  incl := RingHom.id _
  const _ := rfl
  diff hf := merDiff_hol hf

/-- An elementary germ belongs to a finite chain of algebraic,
exponential and logarithmic adjunctions inside the germ field. -/
def ElementaryGerm (z : MerGerm a) : Prop :=
  ∃ T : FieldOver ℂ (MerGerm a), BranchChain (canonical a) T ∧ z ∈ T

theorem Central.elementaryGermIndices {n r : ℝ} (h : Central n r f)
    (ha : a ∈ ball (0:ℂ) r) (he : ElementaryGerm (mer (h.analytic a ha))) :
    n = 0 ∨ n = 1 ∨ n = 5 := by
  obtain ⟨T,chain,member⟩ := he
  exact h.branchIndices ha chain member

end
end LaneEmden.Plane
