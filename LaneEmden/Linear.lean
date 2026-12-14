module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! Proposition 4.11 from the two exclusions of Lemma 4.9.
Here E is the space K of the manuscript, and e plays the role of 1.
The proof only needs linear algebra. -/
namespace LaneEmden

variable {k E : Type*} [Field k] [IsAlgClosed k] [AddCommGroup E] [Module k E]

/-- A derivative-stable finite dimensional space consists of constants
if every eigenvector is constant and a primitive of 1 is impossible. -/
theorem stableSpace (D : E →ₗ[k] E) (e : E)
    (W : Submodule k E) [FiniteDimensional k W]
    (hprim : ∀ f ∈ W, D f ≠ e)
    (heig : ∀ x ∈ W, ∀ a : k, D x = a • x → ∃ c : k, x = c • e)
    (hW : ∀ x ∈ W, D x ∈ W) :
    ∀ x ∈ W, ∃ c : k, x = c • e := by
  let S : Submodule k E := LinearMap.range (D.comp W.subtype)
  have hS : ∀ x ∈ S, D x ∈ S := by
    intro x hx
    obtain ⟨y, rfl⟩ := (show ∃ y : W, D y = x from hx)
    exact ⟨⟨D y, hW y y.property⟩, rfl⟩
  have null : ∀ x ∈ W, D x = 0 := by
    intro x hx
    by_contra hne
    have : Nontrivial S :=
      ⟨⟨⟨D x, ⟨⟨x, hx⟩, rfl⟩⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
    let T : S →ₗ[k] S := D.restrict hS
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue T
    obtain ⟨r, hr⟩ := ha.exists_hasEigenvector
    have hr' : D (r : E) = a • (r : E) := congrArg Subtype.val hr.apply_eq_smul
    obtain ⟨f, hf⟩ := (show ∃ f : W, D f = (r : E) from r.property)
    have hrW : (r : E) ∈ W := hf ▸ hW f f.property
    obtain ⟨c, hc⟩ := heig r hrW a hr'
    have hc0 : c ≠ 0 := by
      intro h
      apply hr.2
      exact Subtype.ext (by simpa [h] using hc)
    apply hprim (c⁻¹ • (f : E)) (W.smul_mem _ f.property)
    rw [map_smul, hf, hc, inv_smul_smul₀ hc0]
  intro x hx
  exact heig x hx 0 (by rw [null x hx, zero_smul])

end LaneEmden
