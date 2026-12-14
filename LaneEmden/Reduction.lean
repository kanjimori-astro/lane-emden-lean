module

public import LaneEmden.TransStep

@[expose] public section

namespace LaneEmden
open IntermediateField
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {D : Derivation k Ω Ω} {M T : FieldOver k Ω} {t u v x theta : Ω}

/-- Both one-step results for (A), including the case that the new
primitive / exponential happens to be algebraic. -/
theorem AB.oneStep (h : AB D M u v) (hc : Closed D M) (hs : Allowed D M t) :
    AlgebraicIndependent (extend M t) ![u,v] := by
  by_cases ha : IsAlgebraic M t
  · exact algebraic_independence h.indep ha
  · exact h.independentAfterTrans hc ha (hs.resolve_left ha)

theorem Closed.sup (h : Closed D M) (h' : Closed D T) : Closed D (M ⊔ T) := by
  have e : M ⊔ T = IntermediateField.adjoin k ((M : Set Ω) ∪ (T : Set Ω)) := by
    rw [adjoin_union, adjoin_self, adjoin_self]
  rw [e]
  apply closed_adjoin
  rw [← e]
  rintro y (hy | hy)
  · exact (show M ≤ M ⊔ T from le_sup_left) (h _ hy)
  · exact (show T ≤ M ⊔ T from le_sup_right) (h' _ hy)

/-- The combined (B) assertion. Proved below as stableLifts. -/
def StableLifts (D : Derivation k Ω Ω) (u v : Ω) : Prop :=
  ∀ (M : FieldOver k Ω) (t : Ω), Closed D M → AB D M u v → Allowed D M t →
    ∀ W : Submodule (extend M t) Ω, FiniteDimensional (extend M t) W →
      (∀ w ∈ W, w ∈ phaseField (extend M t) u v) →
      (∀ w ∈ W, D w ∈ W) → ∀ w ∈ W, w ∈ extend M t

theorem StableLifts.steps (hb : StableLifts D u v) : StepLemmas D u v := by
  have both (N : FieldOver k Ω) (z : Ω) (hc : Closed D N)
      (h : AB D N u v) (hs : Allowed D N z) (he : Closed D (extend N z)) :
      AB D (extend N z) u v := by
    have eq : phaseField (extend N z) u v = extend N z ⊔ phaseField N u v := by
      unfold phaseField extend
      rw [← sup_assoc, sup_eq_left.mpr (show N ≤ N ⊔ IntermediateField.adjoin k {z}
        from le_sup_left)]
    exact ⟨eq.symm ▸ he.sup h.closed, h.oneStep hc hs, hb N z hc h hs⟩
  exact ⟨fun N z hc h ha => both N z hc h (Or.inl ha),
    fun N z hc h _ hs => both N z hc h (Or.inr hs)⟩

/-- The formerly missing lifting assertion is now a theorem. -/
theorem stableLifts [CharZero Ω] (D : Derivation k Ω Ω) (u v : Ω) :
    StableLifts D u v := by
  intro B t hc h hs
  have he := hc.step hs
  by_cases ht : IsAlgebraic B t
  · exact (h.algebraicStep hc ht).stable
  · exact (h.transcendentalStep hc ht (hs.resolve_left ht) he).stable

/-- The exclusion of 6.1 with the base case and both phase identities. -/
theorem noLiouvillian [CharZero Ω] (hx : D x = 1)
    (hu : u = -(x * (-D (D theta) - 2 / x * D theta)) / D theta)
    (hv : v = -(x * D theta) / theta)
    (base : AB (x • D) ⊥ u v)
    (tower : Tower D (IntermediateField.adjoin k {x}) T) : theta ∉ T :=
  excludeFromTower hx hu hv (stepLemmas (x • D) u v) base tower

/-- Only the logarithmic slope needs to be read back from theta.
In particular no division by the derivative of theta is needed here. -/
theorem noLiouvillianFromSlope [CharZero Ω] (hx : D x = 1)
    (hv : v = -(x * D theta) / theta) (base : AB (x • D) ⊥ u v)
    (tower : Tower D (IntermediateField.adjoin k {x}) T) : theta ∉ T := by
  intro ht
  have hxT := tower.le (mem_adjoin_simple_self k x)
  have hvT : v ∈ T := hv.symm ▸
    T.div_mem (T.neg_mem (T.mul_mem hxT (tower.closed theta ht))) ht
  exact ((tower.rescale hx).obstruction base).2.2 hvT

/-- Exclude membership in every chain of algebraic, exponential and
logarithmic adjunctions in the given differential field. -/
theorem noElementaryChain [CharZero Ω] (hx : D x = 1)
    (hv : v = -(x * D theta) / theta) (base : AB (x • D) ⊥ u v)
    (chain : ElementaryChain D (IntermediateField.adjoin k {x}) T) : theta ∉ T := by
  have h0 : Closed D (IntermediateField.adjoin k {x}) := by
    apply closed_adjoin
    rintro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy,hx]; exact one_mem _
  exact noLiouvillianFromSlope hx hv base (chain.toTower h0)

/-- A consequence that does not need either preservation lemma for (B).
Once (A),(B) hold over the constants, adjoining x preserves (A).
Any further algebraic adjunction preserves (A) as well. Hence an element
whose logarithmic slope is v cannot be algebraic over k(x). -/
theorem solutionTranscendental [CharZero Ω] (hx : D x = 1)
    (hv : v = -(x * D theta) / theta)
    (base : AB (x • D) ⊥ u v) :
    Transcendental (IntermediateField.adjoin k {x}) theta := by
  let B := IntermediateField.adjoin k {x}
  have hx0 : x ≠ 0 := by
    intro h; rw [h, map_zero] at hx; exact zero_ne_one hx
  have ok : Allowed (x • D) (⊥ : FieldOver k Ω) x := by
    refine Or.inr (Or.inr ⟨hx0, ?_⟩)
    rw [smul_apply, smul_eq_mul, hx, mul_one, div_self hx0]
    exact one_mem _
  have hi : AlgebraicIndependent B ![u,v] := by
    have e : extend (⊥ : FieldOver k Ω) x = B := sup_eq_right.mpr bot_le
    have ih := base.oneStep (closed_bot _) ok
    rw [e] at ih
    exact ih
  have hc : Closed D B := by
    apply closed_adjoin
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz, hx]; exact one_mem _
  intro ht
  let L := extend B theta
  have halg : IsAlgebraic B theta := ht
  have ind : AlgebraicIndependent L ![u,v] := algebraic_independence hi halg
  have hxL : x ∈ L := (show B ≤ L from le_sup_left) (mem_adjoin_simple_self k x)
  have htL : theta ∈ L :=
    (show IntermediateField.adjoin k {theta} ≤ L from le_sup_right)
      (mem_adjoin_simple_self k theta)
  have hdL : D theta ∈ L := hc.extend_algebraic halg _ htL
  have hvL : v ∈ L := hv.symm ▸ L.div_mem (L.neg_mem (L.mul_mem hxL hdL)) htL
  exact ind.transcendental 1 (isAlgebraic_algebraMap (A := Ω) (⟨v, hvL⟩ : L))

end LaneEmden
