module

public import LaneEmden.Components

@[expose] public section

namespace LaneEmden
open IntermediateField Module
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {D : Derivation k Ω Ω} {M : FieldOver k Ω} {t u v : Ω}

/-- Form the finite M-span of the components of a generating family.
Derivatives of the basis vectors are in N, so the correction term in
the differentiated expansion still has its components in the same span. -/
theorem descendFinite {σ : Type*} {z : σ → Ω}
    {N : IntermediateField M Ω} [FiniteDimensional M N]
    (hc : Closed D M) (hn : ∀ x ∈ N, D x ∈ N)
    (ht : IsAlgebraic M t) (htN : t ∈ N) (hz : AlgebraicIndependent N z)
    (hl : ∀ x ∈ IntermediateField.adjoin M (Set.range z),
      D x ∈ IntermediateField.adjoin M (Set.range z))
    (hB : ∀ S : Submodule M Ω, FiniteDimensional M S →
      (∀ x ∈ S, x ∈ IntermediateField.adjoin M (Set.range z)) →
      (∀ x ∈ S, D x ∈ S) → ∀ x ∈ S, x ∈ M)
    (W : Submodule N Ω) (hw : FiniteDimensional N W)
    (hsub : ∀ w ∈ W, w ∈ IntermediateField.adjoin
      (IntermediateField.adjoin M (Set.range z)) {t})
    (hd : ∀ w ∈ W, D w ∈ W) : ∀ w ∈ W, w ∈ N := by
  classical
  let L := IntermediateField.adjoin M (Set.range z)
  let b := finBasis M N
  let I := Fin (finrank M N)
  obtain ⟨d, g, hgen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.iff_fg.mp hw)
  have hg (j : Fin d) : g j ∈ W := hgen ▸ Submodule.subset_span (Set.mem_range_self j)
  have rep (j : Fin d) :
      ∃ a : I → Ω, (∀ i, a i ∈ L) ∧ ∑ i, (b i : Ω) * a i = g j :=
    packetExpand b ht htN (hsub _ (hg j))
  choose a ha ea using rep
  let f : Fin d × I → Ω := fun ji => a ji.1 ji.2
  let S := Submodule.span M (Set.range f)
  have haS (j : Fin d) (i : I) : a j i ∈ S := Submodule.subset_span ⟨(j,i),rfl⟩
  have sub : ∀ x ∈ S, x ∈ L := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ => y ∈ L) ?_ (zero_mem L)
      (fun _ _ _ _ hh hk => L.add_mem hh hk) ?_ hx
    · rintro _ ⟨⟨j,i⟩,rfl⟩
      exact ha j i
    · intro c y _ hy
      exact L.mul_mem (L.algebraMap_mem c) hy
  have allW : ∀ x ∈ W, x ∈ packets b S := by
    intro x hx
    rw [← hgen] at hx
    refine Submodule.span_induction (p := fun y _ => y ∈ packets b S) ?_
      (Submodule.zero_mem _) (fun _ _ _ _ hy hz => Submodule.add_mem _ hy hz) ?_ hx
    · rintro _ ⟨j,rfl⟩
      exact ⟨a j,haS j,ea j⟩
    · intro c y _ hy
      exact packetScale b c.property hy
  have stable : ∀ x ∈ S, D x ∈ S := by
    apply closedSpan hc
    rintro _ ⟨⟨j,i⟩,rfl⟩
    have dsum : D (g j) = (∑ l, (b l : Ω) * D (a j l)) +
        ∑ l, D (b l : Ω) * a j l := by
      rw [← ea j, map_sum]
      simp only [D.leibniz, smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have corr : ∑ l, D (b l : Ω) * a j l ∈ packets b S :=
      Submodule.sum_mem _ fun l _ => packetTerm b (hn _ (b l).property) (haS j l)
    have main : ∑ l, (b l : Ω) * D (a j l) ∈ packets b S := by
      have ds := allW _ (hd _ (hg j))
      rw [dsum] at ds
      exact (Submodule.add_mem_iff_left _ corr).mp ds
    exact packetRead b hz sub (a := fun l => D (a j l)) (fun l => hl _ (ha j l)) main i
  have res := hB S (Module.Finite.span_of_finite M (Set.finite_range f)) sub stable
  intro w hw'
  obtain ⟨c,hc',rfl⟩ := allW w hw'
  exact N.sum_mem fun i _ => N.mul_mem (b i).property
    (N.algebraMap_mem (⟨c i,res _ (hc' i)⟩ : M))

theorem phase_as_adjoin (M : FieldOver k Ω) (u v : Ω) :
    phaseField M u v =
    (IntermediateField.adjoin M (Set.range ![u,v])).restrictScalars k := by
  have ran : Set.range ![u, v] = ({u, v} : Set Ω) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (hz | hz)
      · exact ⟨0, hz.symm⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp hz).symm⟩
  rw [ran,restrictScalars_adjoin_eq_sup]
  rfl

theorem phase_extend (M : FieldOver k Ω) (u v t : Ω) :
    phaseField (extend M t) u v = extend (phaseField M u v) t := by
  unfold phaseField extend
  rw [sup_assoc, sup_comm (IntermediateField.adjoin k {t}), ← sup_assoc]

/-- Lemma 5.9. Both (A) and (B) survive the algebraic adjunction. -/
theorem AB.algebraicStep [CharZero Ω] (h : AB D M u v) (hc : Closed D M)
    (ht : IsAlgebraic M t) : AB D (extend M t) u v := by
  refine ⟨?_, algebraic_independence h.indep ht, ?_⟩
  · rw [phase_extend]
    let L := phaseField M u v
    have ht' : IsAlgebraic L t := by
      let P := IntermediateField.adjoin M (Set.range ![u,v])
      change IsAlgebraic (phaseField M u v) t
      rw [phase_as_adjoin]
      have hP : IsAlgebraic P t := IsAlgebraic.tower_top P ht
      exact hP
    exact h.closed.extend_algebraic ht'
  · let N := IntermediateField.adjoin M {t}
    let L := IntermediateField.adjoin M (Set.range ![u,v])
    let _ : FiniteDimensional M N := IntermediateField.adjoin.finiteDimensional ht.isIntegral
    have hn := hc.extend_algebraic ht
    have eq : extend M t = N.restrictScalars k := (restrictScalars_adjoin_eq_sup k M {t}).symm
    rw [eq] at hn
    have hl := h.closed
    have hb := h.stable
    rw [phase_as_adjoin] at hl hb
    have pe : phaseField (extend M t) u v =
        ((IntermediateField.adjoin L {t}).restrictScalars M).restrictScalars k := by
      rw [phase_extend, phase_as_adjoin]
      have e := restrictScalars_adjoin_eq_sup k (L.restrictScalars k) {t}
      exact e.symm
    rw [pe,eq]
    exact descendFinite (N := N) (z := ![u,v]) hc hn ht
      (mem_adjoin_simple_self M t) (h.indep.extendScalars N) hl hb

end LaneEmden
