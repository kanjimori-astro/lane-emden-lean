module

public import LaneEmden.Germs

@[expose] public section

namespace LaneEmden.Plane
open Filter
open scoped Topology
noncomputable section
variable {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
variable {a : ℂ} {f g : ℂ → ℂ} {D : Derivation ℂ Ω Ω}

/-- A field embedding of meromorphic germs, compatible with constants and
the derivative of each holomorphic germ. The quotient rule determines
the derivative of every fraction. -/
structure GermExtension (a : ℂ) (D : Derivation ℂ Ω Ω) where
  incl : MerGerm a →+* Ω
  const : ∀ c : ℂ, incl (mer (a := a) (analyticAt_const (v := c))) = algebraMap ℂ Ω c
  diff : ∀ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a), D (incl (mer hf)) = incl (mer hf.deriv)

variable (E : GermExtension a D)

def GermExtension.val (hf : AnalyticAt ℂ f a) : Ω := E.incl (mer hf)

theorem GermExtension.eq (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    E.val hf = E.val hg ↔ f =ᶠ[𝓝 a] g :=
  E.incl.injective.eq_iff.trans (merEq hf hg)

theorem GermExtension.constant (c : ℂ) :
    E.val (analyticAt_const (v := c)) = algebraMap ℂ Ω c := E.const c

theorem GermExtension.zero (hf : AnalyticAt ℂ f a) :
    E.val hf = 0 ↔ ∀ᶠ x in 𝓝 a, f x = 0 := by
  have e := E.eq hf (analyticAt_const (v := 0))
  rw [E.constant,map_zero] at e
  exact e

theorem GermExtension.mul (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    E.val (hf.mul hg) = E.val hf * E.val hg := by
  change E.incl (algebraMap _ _ (germ hf * germ hg)) = _
  rw [map_mul,map_mul]
  rfl

theorem GermExtension.add (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    E.val (hf.add hg) = E.val hf + E.val hg := by
  change E.incl (algebraMap _ _ (germ hf + germ hg)) = _
  rw [map_add,map_add]
  rfl

theorem GermExtension.deriv (hf : AnalyticAt ℂ f a) :
    D (E.val hf) = E.val hf.deriv := E.diff hf

def GermExtension.coord : Ω := E.val analyticAt_id

theorem GermExtension.coord_deriv : D E.coord = 1 := by
  rw [GermExtension.coord,E.deriv]
  have e : E.val (analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := a)).deriv =
      E.val (analyticAt_const (v := 1)) := by
    apply (E.eq _ _).mpr
    filter_upwards with x
    simp
  rw [e,E.constant,map_one]

end
end LaneEmden.Plane
