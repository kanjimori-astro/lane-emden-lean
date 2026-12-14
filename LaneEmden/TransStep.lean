module

public import LaneEmden.Descent

@[expose] public section

namespace LaneEmden
open IntermediateField Polynomial
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {D : Derivation k Ω Ω} {M L : FieldOver k Ω} {t u v : Ω}

theorem extend_inv (M : FieldOver k Ω) (t : Ω) : extend M t⁻¹ = extend M t := by
  unfold extend
  congr 1
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (mem_adjoin_simple_self k t))
  · apply adjoin_simple_le_iff.mpr
    simpa using IntermediateField.inv_mem _ (mem_adjoin_simple_self k t⁻¹)

/-- At s=1/t the primitive and logarithmic cases give Ds=-a s² and Ds=-b s. -/
theorem inverseEquation (hle : M ≤ L)
    (hs : D t ∈ M ∨ (t ≠ 0 ∧ D t / t ∈ M)) :
    ∃ R : L[X], aeval t⁻¹ R = D t⁻¹ ∧ atZero L R = 0 := by
  rcases hs with hp | ⟨ht, he⟩
  · let a : L := ⟨D t, hle hp⟩
    refine ⟨-X^2 * C a,?_,by simp [atZero]⟩
    rw [map_mul,map_neg,map_pow,aeval_X,aeval_C,D.leibniz_inv,smul_eq_mul]
    rfl
  · let b : L := ⟨D t / t,hle he⟩
    refine ⟨-X * C b,?_,by simp [atZero]⟩
    rw [map_mul,map_neg,aeval_X,aeval_C,D.leibniz_inv,smul_eq_mul]
    change -t⁻¹ * (D t / t) = -(t⁻¹ ^ 2) * D t
    rw [div_eq_mul_inv]
    ring

/-- Lemma 5.14. Both conditions survive transcendental primitive and
exponential adjunctions. No hypothesis about the field of new constants. -/
theorem AB.transcendentalStep (h : AB D M u v) (hc : Closed D M)
    (ht : Transcendental M t) (hs : D t ∈ M ∨ (t ≠ 0 ∧ D t / t ∈ M))
    (he : Closed D (extend M t)) : AB D (extend M t) u v := by
  have hl := h.transcendenceStep hc ht hs
  have hcl : Closed D (phaseField (extend M t) u v) := by
    rw [phase_extend]
    apply h.closed.extend_of_deriv
    rw [← phase_extend]
    have htm : t ∈ extend M t := (show IntermediateField.adjoin k {t} ≤ extend M t
      from le_sup_right) (mem_adjoin_simple_self k t)
    exact (show extend M t ≤ phaseField (extend M t) u v from le_sup_left) (he t htm)
  refine ⟨hcl,h.independentAfterTrans hc ht hs,?_⟩
  have hm' : Transcendental M t⁻¹ := fun e => ht (IsAlgebraic.inv_iff.mp e)
  have hl' : Transcendental (phaseField M u v) t⁻¹ := fun e => hl (IsAlgebraic.inv_iff.mp e)
  have ds := inverseEquation (show M ≤ phaseField M u v from le_sup_left) hs
  rw [← extend_inv M t] at he ⊢
  exact h.transStable hl' hm' he ds

theorem stepLemmas [CharZero Ω] (D : Derivation k Ω Ω) (u v : Ω) :
    StepLemmas D u v :=
  ⟨fun _ _ hc h ht _ => h.algebraicStep hc ht,
    fun _ _ hc h ht hs he => h.transcendentalStep hc ht hs he⟩

/-- Theorem 5.15. The only hypotheses are the starting AB conditions
and a finite Liouvillian tower in the ambient differential field. -/
theorem Tower.preserveAB [CharZero Ω] {T : FieldOver k Ω}
    (tower : Tower D M T) (base : AB D M u v) : AB D T u v :=
  tower.propagate (stepLemmas D u v) base

theorem Tower.obstruction [CharZero Ω] {T : FieldOver k Ω}
    (tower : Tower D M T) (base : AB D M u v) :
    AlgebraicIndependent T ![u,v] ∧ u ∉ T ∧ v ∉ T :=
  ⟨(tower.preserveAB base).indep,(tower.preserveAB base).outside⟩

end LaneEmden
