module

public import LaneEmden.Factors

@[expose] public section

namespace LaneEmden.Plane
open Polynomial IntermediateField
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
variable {D : Derivation K Ω Ω} {n : K} {u v w : Ω} {F G : Bivar K}

theorem asFraction (hw : w ∈ phaseField (⊥ : FieldOver K Ω) u v) :
    ∃ F G : Bivar K, IsRelPrime F G ∧ atPair K u v G ≠ 0 ∧
      atPair K u v F = w * atPair K u v G := by
  have ran : Set.range ![u,v] = ({u,v} : Set Ω) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (hz|hz)
      · exact ⟨0,hz.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp hz).symm⟩
  rw [phaseField,bot_sup_eq,← ran] at hw
  obtain ⟨p,q,eq⟩ := (mem_adjoin_range_iff K ![u,v] w).mp hw
  rw [← evalFromMV,← evalFromMV] at eq
  by_cases hne : atPair K u v (fromMV K q) = 0
  · rw [hne,div_zero] at eq
    exact ⟨0,1,isRelPrime_one_right,by simp,by simp [eq]⟩
  obtain ⟨G,F,A,hr,hg,hf⟩ := UniqueFactorizationMonoid.exists_reduced_factors
    (fromMV K q) (fun e => hne (by rw [e,map_zero])) (fromMV K p)
  rw [← hg,map_mul] at hne
  obtain ⟨hc,hG⟩ := mul_ne_zero_iff.mp hne
  rw [← hg,← hf,map_mul,map_mul,mul_div_mul_left _ _ hc] at eq
  exact ⟨F,G,hr.symm,hG,((eq_div_iff hG).mp eq).symm⟩

variable [CharZero K] [IsAlgClosed K]

theorem Orbit.fractionIdentity (h : Orbit D n u v) (hn : n ≠ 0) (ho : n ≠ 1) (hf : n ≠ 5)
    (hu : u ≠ 0) (hv : D v ≠ 0) (he : atPair K u v F = w * atPair K u v G)
    {a b : K} (hd : D w = algebraMap K Ω a * w + algebraMap K Ω b) :
    fieldOp n F * G = F * fieldOp n G + (C (C a)*F + C (C b)*G)*G := by
  apply h.injective hn ho hf hu hv
  simp only [map_mul,map_add,atPair_C,aeval_C,← h.differentiate]
  rw [he,D.leibniz,smul_eq_mul,smul_eq_mul,hd]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem denominatorInvariant (hrel : IsRelPrime F G) {H : Bivar K}
    (e : fieldOp n F * G = F * fieldOp n G + H * G) : G ∣ fieldOp n G := by
  apply hrel.symm.dvd_of_dvd_mul_left
  refine ⟨fieldOp n F - H,?_⟩
  linear_combination -e

end LaneEmden.Plane
