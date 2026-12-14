module

public import LaneEmden.Classification
public import LaneEmden.Base

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
noncomputable section
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def atPair (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R] (u v : R) :
    Bivar K →+* R := eval₂RingHom (aeval v).toRingHom u

theorem atPair_C (u v : R) (P : K[X]) : atPair K u v (C P) = aeval v P := by
  exact eval₂_C _ _

theorem atPair_X (u v : R) : atPair K u v X = u := eval₂_X _ _

def fromMV (K : Type*) [Field K] : MvPolynomial (Fin 2) K →ₐ[K] Bivar K :=
  MvPolynomial.aeval ![(X : Bivar K), C X]

theorem evalFromMV (u v : R) (p : MvPolynomial (Fin 2) K) :
    atPair K u v (fromMV K p) = MvPolynomial.aeval ![u,v] p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [fromMV,MvPolynomial.aeval_C,MvPolynomial.aeval_C]
    change atPair K u v (C (C a)) = _
    rw [atPair_C,aeval_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h]
    unfold fromMV
    rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    fin_cases i
    · exact congrArg (_ * ·) (atPair_X u v)
    · exact congrArg (_ * ·) ((atPair_C u v X).trans (aeval_X v))

theorem fromMV_injective (K : Type*) [Field K] : Function.Injective (fromMV K) := by
  let x : Fin 2 → MvPolynomial (Fin 2) K := MvPolynomial.X
  have he (p : MvPolynomial (Fin 2) K) : atPair K (x 0) (x 1) (fromMV K p) = p := by
    rw [evalFromMV]
    have e : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
    rw [e]
    unfold x
    rw [MvPolynomial.aeval_X_left]; rfl
  exact Function.LeftInverse.injective (f := fromMV K) (g := atPair K (x 0) (x 1)) he

theorem evalSurj (F : Bivar K) : ∃ p, fromMV K p = F := by
  let x : Fin 2 → MvPolynomial (Fin 2) K := MvPolynomial.X
  have X0 : fromMV K (x 0) = X := MvPolynomial.aeval_X ![X,C X] 0
  have X1 : fromMV K (x 1) = C X := MvPolynomial.aeval_X ![X,C X] 1
  induction F using Polynomial.induction_on with
  | C f =>
    induction f using Polynomial.induction_on with
    | C a =>
      exact ⟨MvPolynomial.C a,MvPolynomial.aeval_C ![X,C X] a⟩
    | add f g hf hg =>
      obtain ⟨p,hp⟩ := hf
      obtain ⟨q,hq⟩ := hg
      exact ⟨p+q,by rw [map_add,hp,hq,map_add]⟩
    | monomial i a ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨p*x 1,by rw [map_mul,hp,X1,pow_succ,← mul_assoc,← map_mul]⟩
  | add f g hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q,by rw [map_add,hp,hq]⟩
  | monomial i a ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p*x 0,by rw [map_mul,hp,X0,pow_succ,mul_assoc]⟩

theorem pair_independent_iff {Ω : Type*} [Field Ω] [Algebra K Ω] (u v : Ω) :
    AlgebraicIndependent K ![u,v] ↔ Function.Injective (atPair K u v) := by
  constructor
  · intro h f g e
    obtain ⟨p,rfl⟩ := evalSurj f
    obtain ⟨q,rfl⟩ := evalSurj g
    rw [evalFromMV,evalFromMV] at e
    exact congrArg _ (h e)
  · intro h p q e
    apply fromMV_injective K
    apply h
    rwa [evalFromMV,evalFromMV]

end
end LaneEmden.Plane
