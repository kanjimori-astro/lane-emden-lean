module

public import LaneEmden.Center

@[expose] public section

namespace LaneEmden.Plane
open Filter
open scoped Topology
noncomputable section
variable {a : ℂ} {f g : ℂ → ℂ}

/-- Holomorphic germs, defined by ordinary equality on a neighborhood. -/
def hol (a : ℂ) : Subring (Germ (𝓝 a) ℂ) where
  carrier := {p | ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ (f : Germ (𝓝 a) ℂ) = p}
  zero_mem' := ⟨fun _ => 0,analyticAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1,analyticAt_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.neg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.mul hg,rfl⟩

def germ (hf : AnalyticAt ℂ f a) : hol a := ⟨f, f, hf, rfl⟩

theorem germEq (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    germ hf = germ hg ↔ f =ᶠ[𝓝 a] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem germZero (hf : AnalyticAt ℂ f a) :
    germ hf = 0 ↔ ∀ᶠ x in 𝓝 a, f x = 0 :=
  germEq hf (analyticAt_const (v := 0))

theorem germ_rep (p : hol a) : ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f a), germ hf = p := by
  obtain ⟨f,hf,he⟩ := p.property
  exact ⟨f,hf,Subtype.ext he⟩

/-- Isolated zeros give the integral domain property. -/
instance holDomain (a : ℂ) : IsDomain (hol a) := by
  have : NoZeroDivisors (hol a) := by
    constructor
    intro p q
    obtain ⟨f,hf,rfl⟩ := germ_rep p
    obtain ⟨g,hg,rfl⟩ := germ_rep q
    intro h
    have e := (germZero (hf.mul hg)).mp h
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
    · exact Or.inl ((germZero hf).mpr h0)
    refine Or.inr ((germZero hg).mpr ?_)
    have h2 : ∀ᶠ z in 𝓝[≠] a, g z = 0 := by
      filter_upwards [h1,e.filter_mono nhdsWithin_le_nhds] with z hz he
      exact (mul_eq_zero.mp he).resolve_left hz
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h0 | h3
    · exact h0
    obtain ⟨z,hz,hz'⟩ := (h2.and h3).exists
    exact False.elim (hz' hz)
  exact NoZeroDivisors.to_isDomain _

/-- Meromorphic germs as fractions of holomorphic germs. -/
abbrev MerGerm (a : ℂ) := FractionRing (hol a)

def mer (hf : AnalyticAt ℂ f a) : MerGerm a :=
  algebraMap (hol a) (MerGerm a) (germ hf)

theorem merEq (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    mer hf = mer hg ↔ f =ᶠ[𝓝 a] g :=
  (IsFractionRing.injective (hol a) (MerGerm a)).eq_iff.trans (germEq hf hg)

end
end LaneEmden.Plane
