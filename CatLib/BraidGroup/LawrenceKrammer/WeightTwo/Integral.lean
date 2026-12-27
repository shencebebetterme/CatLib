/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:09:16 +08:00
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.TensorAction
public import CatLib.BraidGroup.LawrenceKrammer.Homology.Comparison
public import CatLib.BraidGroup.LawrenceKrammer.QuantumParameters
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Specializing the integral highest weight space

The mixed coordinates of an integral highest vector determine its
diagonal coordinates up to multiplication by the raising coefficient.
After scalar extension to a field where this coefficient does not
vanish, the integral kernel therefore gives the whole highest space.
No freeness assumption on the integral kernel is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.LawrenceKrammer.WeightTwo
open TensorProduct CatLib.DiscBraid

variable {R : Type*} [CommRing R] (q s : Rˣ) (n : ℕ)

section
variable (k : Type*) [Field k] [Algebra R k]

/-- The scaled columns become a basis after specialization. -/
def baseChangeColumns (hr : algebraMap R k (raiseTwoCoeff q s) ≠ 0) :
    k ⊗[R] (Pair n → R) ≃ₗ[k] k ⊗[R] highest q s n := by
  let f := (integralColumns q s n).baseChange k
  let g := (mixedCoordinates q s n).baseChange k
  refine LinearEquiv.ofBijective f (bijective_of_comp_smul_id f g hr ?_ ?_)
  · unfold f g
    rw [IsScalarTower.algebraMap_smul,← LinearMap.baseChange_comp,
      mixed_integralColumns,LinearMap.baseChange_smul,LinearMap.baseChange_id]
  · unfold f g
    rw [IsScalarTower.algebraMap_smul,← LinearMap.baseChange_comp,
      integralColumns_mixed,LinearMap.baseChange_smul,LinearMap.baseChange_id]

end

theorem map_raiseTwoCoeff {S : Type*} [CommRing S] (f : R →+* S) :
    f (raiseTwoCoeff q s) =
      raiseTwoCoeff (Units.map f.toMonoidHom q) (Units.map f.toMonoidHom s) := by
  rw [raiseTwoCoeff,raiseTwoCoeff,map_mul,map_add,map_sub,map_mul,map_mul,← map_inv,← map_inv]
  rfl

/-- A Laurent monomial as a unit of the bivariate Laurent ring. -/
def monomial (a : ℤ × ℤ) : DeckRingˣ :=
  ((Group.isUnit (Multiplicative.ofAdd a)).map (MonoidAlgebra.of ℤ _)).unit

/-- The integral highest weight lattice over ℤ[q±¹,s±¹]. -/
abbrev lattice (n : ℕ) := highest (monomial (1,0)) (monomial (0,1)) n

variable {k : Type*} [Field k] {q s : kˣ}

theorem specialize_raising :
    laurentEval q s (raiseTwoCoeff (monomial (1,0)) (monomial (0,1))) = raiseTwoCoeff q s := by
  have a : Units.map (laurentEval q s).toMonoidHom (monomial (1,0)) = q :=
    Units.ext (laurentEval_fst q s)
  have b : Units.map (laurentEval q s).toMonoidHom (monomial (0,1)) = s :=
    Units.ext (laurentEval_snd q s)
  rw [map_raiseTwoCoeff,a,b]

/-- Base change of the integral highest weight lattice gives the actual
kernel of the quantum raising operator at level two. -/
def latticeEquiv (hd : (q : k) - (q : k)⁻¹ ≠ 0) (hr : raiseTwoCoeff q s ≠ 0) (n : ℕ) :
    letI : Algebra DeckRing k := (laurentEval q s).toAlgebra
    k ⊗[DeckRing] lattice n ≃ₗ[k] tensorHighest q s n :=
  letI : Algebra DeckRing k := (laurentEval q s).toAlgebra
  (baseChangeColumns (monomial (1,0)) (monomial (0,1)) n k
    ((specialize_raising (q := q) (s := s)).symm ▸ hr)).symm.trans
      ((TensorProduct.piScalarRight DeckRing k k (Pair n)).trans (pairEquiv hd hr n))

theorem latticeEquiv_columns (hd : (q : k) - (q : k)⁻¹ ≠ 0)
    (hr : raiseTwoCoeff q s ≠ 0) (x : Pair n → DeckRing) :
    letI : Algebra DeckRing k := (laurentEval q s).toAlgebra
    (latticeEquiv hd hr n (1 ⊗ₜ[DeckRing] integralColumns (monomial (1,0)) (monomial (0,1)) n x)).val =
      columns q s n (laurentEval q s ∘ x) := by
  let : Algebra DeckRing k := (laurentEval q s).toAlgebra
  let a := baseChangeColumns (monomial (1,0)) (monomial (0,1)) n k
    (show algebraMap DeckRing k _ ≠ 0 from (specialize_raising (q := q) (s := s)).symm ▸ hr)
  change ((a.symm.trans ((TensorProduct.piScalarRight DeckRing k k (Pair n)).trans
    (pairEquiv hd hr n))) (a (1 ⊗ₜ[DeckRing] x))).val = _
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply,
    pairEquiv_apply,TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  simp only [Algebra.smul_def,mul_one]
  rfl

open scoped Matrix
variable [CharZero k]

/-- Algebraic independence of the two deck parameters at the quantum specialization. -/
theorem independent_parameters (hind : AlgebraicIndependent ℚ ![(q : k),(s : k)]) :
    AlgebraicIndependent ℚ ![((s⁻¹ ^ 2 : kˣ) : k),((-q ^ 2 : kˣ) : k)] := by
  let a := s⁻¹ ^ 2
  let b := -q ^ 2
  have ind : AlgebraicIndependent ℤ
      ![(monomial (1,0) : DeckRing),(monomial (0,1) : DeckRing)] := eval₂Hom_of_injective
  have i := laurentEval_quantum_injective q s (hind.restrictScalars (R := ℤ) Rat.intCast_injective)
  have e : (laurentEval a b).toIntAlgHom ∘
      ![(monomial (1,0) : DeckRing),(monomial (0,1) : DeckRing)] = ![(a : k),(b : k)] := by
    funext j
    fin_cases j
    · exact laurentEval_fst a b
    · exact laurentEval_snd a b
  have h := ind.map' (f := (laurentEval a b).toIntAlgHom) i
  erw [e] at h
  have : Algebra.IsAlgebraic ℤ ℚ := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
  exact h.extendScalars ℚ

variable (F : Type*) [Field F] [Algebra k F]

theorem quantum_specialization_injective (hind : AlgebraicIndependent ℚ ![(q : k),(s : k)]) :
    Function.Injective ((algebraMap k F).comp (laurentEval (s⁻¹ ^ 2) (-q ^ 2))) :=
  (algebraMap k F).injective.comp
    (laurentEval_quantum_injective q s (hind.restrictScalars (R := ℤ) Rat.intCast_injective))

/-- The embedding of the deck fraction field into any extension of the
quantum parameter field, including its algebraic closure. -/
def quantumEmbedding (hind : AlgebraicIndependent ℚ ![(q : k),(s : k)]) :
    FractionRing DeckRing →+* F :=
  IsFractionRing.lift (quantum_specialization_injective F hind)

theorem quantumEmbedding_eval (hind : AlgebraicIndependent ℚ ![(q : k),(s : k)]) (x : DeckRing) :
    quantumEmbedding F hind (algebraMap DeckRing (FractionRing DeckRing) x) =
      algebraMap k F (laurentEval (s⁻¹ ^ 2) (-q ^ 2) x) :=
  IsFractionRing.lift_algebraMap (quantum_specialization_injective F hind) x

/-- The deck embedding used for homological base change agrees with
restriction of the fraction-field embedding to Laurent polynomials. -/
theorem quantumEmbedding_comp (hind : AlgebraicIndependent ℚ ![(q : k),(s : k)]) :
    (quantumEmbedding F hind).comp (algebraMap DeckRing (FractionRing DeckRing)) =
      (algebraMap k F).comp (laurentEval (s⁻¹ ^ 2) (-q ^ 2)) :=
  RingHom.ext (quantumEmbedding_eval F hind)

end CatLib.LawrenceKrammer.WeightTwo
