/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:24:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarComparison
public import CatLib.FusionCategory.Frobenius.BarScalars

/-! # Scalar equivariance of the third Hochschild comparison

A scalar acts by left multiplication in the coefficient slot in both
complexes. The cyclic face uses commutativity of invariant vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [BraidedCategory C] [IsCommMonObj B]
local notation "Reg" => Bimod.regular (Mon.mk B)
local notation "R" => (𝟙_ C ⟶ B)

omit [BraidedCategory C] [IsCommMonObj B] in
theorem comp_left_regular (a x : R) :
    x ≫ Invariant.left B Reg a = invMul B a x := by
  erw [Invariant.comp_left B Reg a x]
  exact (Category.assoc _ _ _).symm

theorem invMul_comm (a x : R) : invMul B a x = invMul B x a := by
  rw [← comp_left_regular, Invariant.regular]
  erw [Invariant.comp_right B Reg a x]
  rw [← unitors_inv_equal]
  exact (Category.assoc _ _ _).symm

theorem invMul_swap (a b c : R) :
    invMul B a (invMul B b c) = invMul B b (invMul B a c) := by
  rw [← invMul_assoc, invMul_comm B a b, invMul_assoc]

variable [Abelian C] [MonoidalPreadditive C] (k : Type*) [Field k] [Linear k C]
    [MonoidalLinear k C] (a : 𝟙_ C ⟶ B)
local notation "T" => TensorProduct.map
local notation "I" => (LinearMap.id : R →ₗ[k] R)

def mulPoint : R →ₗ[k] R := Linear.rightComp k (𝟙_ C) (Invariant.left B Reg a)

omit [IsCommMonObj B] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem mulPoint_apply (x : R) : mulPoint B k a x = invMul B a x :=
  comp_left_regular B a x

def mulTwo : OrdinaryTwo B k →ₗ[k] OrdinaryTwo B k := T (T (mulPoint B k a) I) I
def mulThree : OrdinaryThree B k →ₗ[k] OrdinaryThree B k := T (mulTwo B k a) I
def mulFour : OrdinaryFour B k →ₗ[k] OrdinaryFour B k := T (mulThree B k a) I

theorem mulThree_comm :
    (ordinaryThree B k).comp (mulThree B k a) = (mulTwo B k a).comp (ordinaryThree B k) := by
  ext x y z t
  simp [mulThree, mulTwo, mulPoint_apply, ordinaryThree, invRight, invExtend,
    invCyclic, invMul_assoc, invMul_swap B t a]

theorem mulFour_comm :
    (ordinaryFour B k).comp (mulFour B k a) = (mulThree B k a).comp (ordinaryFour B k) := by
  ext x y z t u
  simp [mulFour, mulThree, mulTwo, mulPoint_apply, ordinaryFour, invRight, invExtend,
    invCyclic, invMul_assoc, invMul_swap B u a]

attribute [local instance] ordinaryFourGroup

def ordinaryAction : ordinaryWindow B k ⟶ ordinaryWindow B k where
  τ₁ := ModuleCat.ofHom (mulFour B k a)
  τ₂ := ModuleCat.ofHom (mulThree B k a)
  τ₃ := ModuleCat.ofHom (mulTwo B k a)
  comm₁₂ := ModuleCat.hom_ext (mulFour_comm B k a)
  comm₂₃ := ModuleCat.hom_ext (mulThree_comm B k a)

variable {k} (p : Rotation k C)
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]

theorem compareThree_mul (x : OrdinaryThree B k) :
    compareThree B k (mulThree B k a x) =
      (coefficient B p Reg a).f 3 (compareThree B k x) := by
  rw [coefficient_apply]
  change compareThree B k (mulThree B k a x) =
    compareThree B k x ≫ Invariant.left B (step B (step B (step B Reg))) a
  rw [left_step, left_step, left_step]
  let L := Linear.rightComp k (𝟙_ C) (Invariant.left B Reg a ▷ B ▷ B ▷ B)
  suffices h : (compareThree B k).comp (mulThree B k a) = L.comp (compareThree B k) from
    LinearMap.congr_fun h x
  ext b c d e
  change pair (pair (pair (b ≫ Invariant.left B Reg a) c) d) e =
    pair (pair (pair b c) d) e ≫ Invariant.left B Reg a ▷ B ▷ B ▷ B
  erw [pair_left, pair_left, pair_left]

/-- Equivariance on third homology. Only the middle component of the
comparison square has to be checked after passage to homology. -/
theorem mapThree_scalar :
    ShortComplex.homologyMap (ordinaryAction B k a) ≫ mapThree B p =
      mapThree B p ≫ HomologicalComplex.homologyMap (coefficient B p Reg a) 3 := by
  let K := invariantComplex B p Reg
  let i := (K.isoSc' 4 3 2 (by simp) (by simp)).inv
  let t := (HomologicalComplex.shortComplexFunctor _ _ 3).map (coefficient B p Reg a)
  let f := compareWindow B p
  let u := ordinaryAction B k a
  change ShortComplex.homologyMap u ≫ ShortComplex.homologyMap f ≫ ShortComplex.homologyMap i =
    (ShortComplex.homologyMap f ≫ ShortComplex.homologyMap i) ≫ ShortComplex.homologyMap t
  rw [← ShortComplex.homologyMap_comp f i, ← ShortComplex.homologyMap_comp,
    ← ShortComplex.homologyMap_comp]
  have h : (u ≫ f ≫ i).τ₂ = ((f ≫ i) ≫ t).τ₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact compareThree_mul B a p x
  rw [← cancel_epi (ordinaryWindow B k).homologyπ, ← cancel_mono (K.sc 3).homologyι,
    Category.assoc, Category.assoc, ShortComplex.π_homologyMap_ι,
    ShortComplex.π_homologyMap_ι, h]

end CatLib.Frobenius.Hochschild.Bar
