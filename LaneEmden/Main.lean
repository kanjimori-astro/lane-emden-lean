module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import LaneEmden.Disc
public import LaneEmden.Extension

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric IntermediateField
open scoped Topology
noncomputable section
variable {Ω : Type*} [Field Ω] [Algebra ℂ Ω] {D : Derivation ℂ Ω Ω}
variable {n r : ℝ} {f : ℂ → ℂ} {a : ℂ}

theorem Central.radial (h : Central n r f) (ha : a ∈ ball (0:ℂ) r)
    (E : GermExtension a D) :
    RadialData D (n:ℂ) E.coord (E.val (h.analytic a ha)) (E.val (h.power a ha)) := by
  have hf := h.analytic a ha
  have hz := h.power a ha
  have hi : AnalyticAt ℂ id a := analyticAt_id
  have h2 : AnalyticAt ℂ (fun _ => (2:ℂ)) a := analyticAt_const
  have hn : AnalyticAt ℂ (fun _ => (n:ℂ)) a := analyticAt_const
  refine ⟨E.coord_deriv,?_,?_,?_,?_⟩
  · exact fun e => Complex.slitPlane_ne_zero (h.slit ha) ((E.zero hf).mp e).self_of_nhds
  · exact fun e => (Complex.cpow_ne_zero_iff.mpr (Or.inl
      (Complex.slitPlane_ne_zero (h.slit ha)))) ((E.zero hz).mp e).self_of_nhds
  · have e := (E.zero (((hi.mul hf.deriv.deriv).add (h2.mul hf.deriv)).add
      (hi.mul hz))).mpr (by
        filter_upwards [isOpen_ball.mem_nhds ha] with x hx
        exact h.cleared hx)
    rw [E.deriv,E.deriv,← map_ofNat (algebraMap ℂ Ω) 2,← E.constant, GermExtension.coord,
      ← E.mul hi hf.deriv.deriv,← E.mul h2 hf.deriv,← E.mul hi hz,
      ← E.add,← E.add]
    exact e
  · have e := (E.eq (hf.mul hz.deriv) ((hn.mul hz).mul hf.deriv)).mpr (by
      filter_upwards [isOpen_ball.mem_nhds ha] with x hx
      exact h.powerDeriv hx)
    rw [E.deriv,E.deriv,← E.constant,← E.mul hf hz.deriv,← E.mul hn hz,← E.mul]
    exact e

theorem Central.centerTest (h : Central n r f) (ha : a ∈ ball (0:ℂ) r)
    (E : GermExtension a D) :
    (algebraMap ℂ Ω (n:ℂ) - 1) * E.coord * D (E.val (h.analytic a ha)) +
      2 * E.val (h.analytic a ha) ≠ 0 := by
  have hf := h.analytic a ha
  have hi : AnalyticAt ℂ id a := analyticAt_id
  have h2 : AnalyticAt ℂ (fun _ => (2:ℂ)) a := analyticAt_const
  have hn : AnalyticAt ℂ (fun _ => (n:ℂ)-1) a := analyticAt_const
  intro e
  apply h.nonstationary ha
  apply (E.zero (((hn.mul hi).mul hf.deriv).add (h2.mul hf))).mp
  rw [E.deriv] at e
  rw [← map_ofNat (algebraMap ℂ Ω) 2,← map_one (algebraMap ℂ Ω),← map_sub,
    ← E.constant,← E.constant,GermExtension.coord,← E.mul hn hi,
    ← E.mul _ hf.deriv,← E.mul h2 hf,← E.add] at e
  exact e

variable [CharZero Ω] {T : FieldOver ℂ Ω}

/-- Theorem 6.1, necessity, for every representative disc, every point
and every differential extension containing the meromorphic germs. -/
theorem Central.necessaryIndices (h : Central n r f) (ha : a ∈ ball (0:ℂ) r)
    (E : GermExtension a D)
    (tower : Tower D (IntermediateField.adjoin ℂ {E.coord}) T)
    (member : E.val (h.analytic a ha) ∈ T) : n = 0 ∨ n = 1 ∨ n = 5 := by
  have e := (h.radial ha E).necessaryIndices (h.centerTest ha E) tower member
  exact_mod_cast e

theorem Central.elementaryIndices (h : Central n r f) (ha : a ∈ ball (0:ℂ) r)
    (E : GermExtension a D)
    (chain : ElementaryChain D (IntermediateField.adjoin ℂ {E.coord}) T)
    (member : E.val (h.analytic a ha) ∈ T) : n = 0 ∨ n = 1 ∨ n = 5 := by
  have hc : Closed D (IntermediateField.adjoin ℂ {E.coord}) := by
    apply closed_adjoin
    rintro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy,E.coord_deriv]
    exact one_mem _
  exact h.necessaryIndices ha E (chain.toTower hc) member

end
end LaneEmden.Plane
