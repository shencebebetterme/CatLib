/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:36:05 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Fourier
public import CatLib.FusionCategory.Sphericalization.MarkedProductLine
public import CatLib.Models.GradedVec.Twist.DoubleRibbon
public import CatLib.FusionCategory.Finiteness.Pivotal
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import CatLib.FusionCategory.Dimension.GlobalDimension
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Failure of the printed Fourier inverse on graded vector spaces -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable.Graded
open CategoryTheory MonoidalCategory BalancedCover TwistedGradedVec GrothendieckRing
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable (Γ : Type) [CommGroup Γ] [Fintype Γ]
local notation "V" => Vec Γ
local notation "E" => degreeClasses (trivialCocycle Γ)
local notation "ss" => IsMultifusionCategory.semisimple (C := V) (k := ℂ)
local notation "P" => normalizedPivot (trivialCocycle Γ)

def product (x y : Γ) : ((E) x).rep ⊗ ((E) y).rep ≅ ((E) (x * y)).rep :=
  (SimpleClass.repOfIso (GradedVec.line ℂ x) ⊗ᵢ SimpleClass.repOfIso (GradedVec.line ℂ y)) ≪≫
    GradedVec.lineTensorIso ℂ x y ≪≫ (SimpleClass.repOfIso (GradedVec.line ℂ (x*y))).symm

def grading (χ : Γ →* ℂˣ) : SemisimpleGrading ℂ (V) ℂˣ where
  degree i := χ ((E).symm i)
  mul_degree i j l h := by
    obtain ⟨x,rfl⟩ := (E).surjective i
    obtain ⟨y,rfl⟩ := (E).surjective j
    obtain ⟨f,n⟩ := (composition_coeff_ne_zero_iff ℂ (ss) _ _ _).mp h
    have e : l = (E) (x*y) := by
      by_contra hn
      have z := simpleClass_hom_finrank ℂ l ((E) (x*y))
      rw [ite_eq_right hn] at z
      let := Module.finrank_zero_iff.mp z
      exact n ((cancel_mono (product Γ x y).hom).1 (Subsingleton.elim _ _))
    simp [e]

def pivot (χ : Γ →* ℂˣ) := (P).modify (TensorIdentityAut.ofCharacter ℂ (ss) ((grading Γ χ).lift _))

theorem dimension (χ : Γ →* ℂˣ) (x : Γ) :
    d ℂ (pivot Γ χ) ((E) x) = (χ x : ℂ) := by
  let i := (E) x
  change quantumDimensionLinear ℂ i.rep
    ((TensorIdentityAut.ofCharacter ℂ (ss) ((grading Γ χ).lift _)).app i.rep ≫
      (P).iso.hom.app i.rep) = _
  rw [TensorIdentityAut.ofCharacter_app,semisimpleUniversalGrading,(grading Γ χ).lift_degree,Linear.smul_comp,
    Category.id_comp,map_smul]
  change (χ ((E).symm ((E) x)) : ℂ) * pivotalDimension ℂ (P) i.rep = _
  rw [Equiv.symm_apply_apply,normalizedPivot_simple,mul_one]

theorem commutative : IsMulCommutative (ℂ ⊗[ℤ] GrothendieckRing (V)) := by
  let := Fintype.ofEquiv Γ (E)
  let b := (compositionBasis (C := V) ℂ).baseChange ℂ
  have t (x y : Γ) : b ((E) x) * b ((E) y) = b ((E) (x*y)) := by
    simp only [b,Module.Basis.baseChange_apply,compositionBasis_apply,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,← of_tensor,of_iso (product Γ x y)]
  refine ⟨⟨fun a c => ?_⟩⟩
  rw [← b.sum_repr a,← b.sum_repr c,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨x,rfl⟩ := (E).surjective i
  obtain ⟨y,rfl⟩ := (E).surjective j
  rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,t,t,mul_comm x]

theorem unequal (χ : Γ →* ℂˣ) (x : Γ) (h : (χ x : ℂ)^2 ≠ 1) :
    d ℂ (pivot Γ χ) ((E) x) ≠ d ℂ (pivot Γ χ) (fusionDualClass ℂ ((E) x)) := by
  intro eq
  have e := squaredNormOfIso_independent ℂ (X := ((E) x).rep) ((pivot Γ χ).iso.app ((E) x).rep)
    ((P).iso.app ((E) x).rep)
  let := simple_rightDual ℂ ((E) x).rep
  rw [squaredNorm_pivotal,squaredNorm_pivotal,normalizedPivot_simple,
    normalizedPivot_simple,one_mul] at e
  apply h
  rw [← dimension Γ χ x,sq]
  conv_lhs => rhs; rw [eq,dual_dim]
  exact e

abbrev Three := ↥(rootsOfUnity 3 ℂ)
local instance : Fintype Three := Fintype.ofFinite _
local instance : Fintype (SimpleClass (Vec Three)) :=
  Fintype.ofEquiv Three (degreeClasses (trivialCocycle Three))

def cubic := pivot Three (rootsOfUnity 3 ℂ).subtype
local notation "M" => categoricalDimOfIso ℂ (fun i : SimpleClass (Vec Three) => cubic.iso.app i.rep)
local notation "adj" => (inductionAdjunction (C := Vec Three) ℂ).2

/-- Even for the commutative, nondegenerate fusion category Vec of the cube roots
of unity, a pivotal structure can distinguish the two nontrivial lines. -/
theorem counterexample :
    IsMulCommutative (ℂ ⊗[ℤ] GrothendieckRing (Vec Three)) ∧
    ∃ (n : (M) ≠ 0) (i : SimpleClass (Vec Three)),
      (fourier ℂ (adj) cubic n).symm (internalCharacter ℂ (adj) cubic i.rep) ≠
        ((M) / d ℂ cubic i) • projector ℂ (adj) cubic (fusionDualClass ℂ i) := by
  have w := Complex.isPrimitiveRoot_exp 3 (by decide)
  refine ⟨commutative Three,categoricalDimOfIso_ne_zero ℂ _,
    degreeClasses (trivialCocycle Three) w.toRootsOfUnity,?_⟩
  rw [Ne,printed_iff]
  exact unequal Three _ _ fun e => (by decide : ¬3 ∣ (2 : ℕ)) (w.dvd_of_pow_eq_one 2 e)

end CatLib.FusionCenter.CharacterTable.Graded
