/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:06:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HochschildFour
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.Abel

/-!
# Comparison with ordinary Hochschild chains on the invariant algebra

For an algebra object `B`, the ordinary algebra of invariant vectors has
underlying space `𝟙_ C ⟶ B`. Separate invariant vectors can be tensored to
give a chain in the larger space of invariant morphisms. We compare the
boundaries in degrees three and four without assuming this spans the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z U V : C}

/-- Tensor two invariant vectors in the given order. -/
def pair (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y) : 𝟙_ C ⟶ X ⊗ Y :=
  (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)

@[reassoc]
theorem pair_left (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y) (g : X ⟶ Z) :
    pair a b ≫ g ▷ Y = pair (a ≫ g) b := by
  simp only [pair, tensorHom_def', Category.assoc, comp_whiskerRight]

@[reassoc]
theorem pair_right (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y) (g : Y ⟶ Z) :
    pair a b ≫ X ◁ g = pair a (b ≫ g) := by
  simp only [pair, tensorHom_def, Category.assoc, whiskerLeft_comp]

@[reassoc]
theorem pair_assoc (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y) (c : 𝟙_ C ⟶ Z) :
    pair (pair a b) c ≫ (α_ _ _ _).hom = pair a (pair b c) := by
  unfold pair
  monoidal

@[reassoc]
theorem pair_assoc_inv (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y) (c : 𝟙_ C ⟶ Z) :
    pair a (pair b c) ≫ (α_ _ _ _).inv = pair (pair a b) c := by
  rw [← pair_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (B : C) [MonObj B]

/-- Multiplication in the invariant algebra. -/
def invMul (a b : 𝟙_ C ⟶ B) := pair a b ≫ μ[B]

theorem invMul_assoc (a b c : 𝟙_ C ⟶ B) :
    invMul B (invMul B a b) c = invMul B a (invMul B b c) := by
  unfold invMul
  rw [← pair_left, Category.assoc, MonObj.mul_assoc, pair_assoc_assoc, pair_right_assoc]

theorem right_pair (a : 𝟙_ C ⟶ X) (b c : 𝟙_ C ⟶ B) :
    pair (pair a b) c ≫ right B X = pair a (invMul B b c) := by
  rw [right, pair_assoc_assoc, pair_right, invMul]

omit [MonObj B] in
theorem extend_pair (a : 𝟙_ C ⟶ B) (b : 𝟙_ C ⟶ X) (c : 𝟙_ C ⟶ B)
    (l : B ⊗ X ⟶ X) :
    pair a (pair b c) ≫ extend B l = pair (pair a b ≫ l) c := by
  rw [extend, pair_assoc_inv_assoc, pair_left]

/-- The pivotal rotation restricts to an ordinary swap on separated invariants. -/
theorem rotate_pair [RightRigidCategory C] (p : PivotalStructure C)
    (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y) :
    rotateForm p X Y (pair a b) = pair b a := by
  have hu : p.iso.app (𝟙_ C) = FusionCenter.doubleDualUnit := Iso.ext (pivotal_unit_component p)
  have he : pair a b = (a ≫ (ρ_ X).inv) ≫ X ◁ b := by rw [pair, tensorHom_def]; monoidal
  rw [he, rotateForm_natural_rest, rotateForm_to_unit p hu]
  rw [pair, tensorHom_def']
  monoidal

variable [Preadditive C] [MonoidalPreadditive C]
    (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

/-- Tensor products on invariant vectors as a linear map. -/
def pairLinear (X Y : C) :
    (𝟙_ C ⟶ X) ⊗[k] (𝟙_ C ⟶ Y) →ₗ[k] (𝟙_ C ⟶ X ⊗ Y) :=
  TensorProduct.lift {
    toFun := fun a => {
      toFun := pair a
      map_add' := by intros; simp [pair, tensorHom_def, Preadditive.comp_add]
      map_smul' := by intros; simp [pair, tensorHom_def, Linear.comp_smul] }
    map_add' := by intros; ext; simp [pair, tensorHom_def', Preadditive.comp_add]
    map_smul' := by intros; ext; simp [pair, tensorHom_def', Linear.comp_smul] }

@[simp]
theorem pairLinear_tmul (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y) :
    pairLinear k X Y (a ⊗ₜ[k] b) = pair a b := rfl

local notation "R" => (𝟙_ C ⟶ B)
local notation "T" => TensorProduct.map
local notation "I" => (LinearMap.id : R →ₗ[k] R)

/-- Invariant multiplication as a linear map on the algebraic tensor product. -/
def invMulLinear : R ⊗[k] R →ₗ[k] R where
  toFun x := pairLinear k B B x ≫ μ[B]
  map_add' := by intros; rw [map_add, Preadditive.add_comp]
  map_smul' := by intros; rw [map_smul, Linear.smul_comp]; rfl

@[simp]
theorem invMulLinear_tmul (a b : R) : invMulLinear B k (a ⊗ₜ[k] b) = invMul B a b := rfl

abbrev OrdinaryTwo := (R ⊗[k] R) ⊗[k] R
abbrev OrdinaryThree := OrdinaryTwo B k ⊗[k] R
abbrev OrdinaryFour := OrdinaryThree B k ⊗[k] R

def compareTwo : OrdinaryTwo B k →ₗ[k] (𝟙_ C ⟶ (B ⊗ B) ⊗ B) :=
  (pairLinear k _ _).comp (T (pairLinear k B B) I)

def compareThree : OrdinaryThree B k →ₗ[k] ChainsThree B :=
  (pairLinear k _ _).comp (T (compareTwo B k) I)

def compareFour : OrdinaryFour B k →ₗ[k] ChainsFour B :=
  (pairLinear k _ _).comp (T (compareThree B k) I)

def invRight (M : Type*) [AddCommGroup M] [Module k M] :
    (M ⊗[k] R) ⊗[k] R →ₗ[k] M ⊗[k] R :=
  (T LinearMap.id (invMulLinear B k)).comp (TensorProduct.assoc k M R R).toLinearMap

def invExtend {M : Type*} [AddCommGroup M] [Module k M] (l : R ⊗[k] M →ₗ[k] M) :
    R ⊗[k] (M ⊗[k] R) →ₗ[k] M ⊗[k] R :=
  (T l I).comp (TensorProduct.assoc k R M R).symm.toLinearMap

def invCyclic {M : Type*} [AddCommGroup M] [Module k M] (l : R ⊗[k] M →ₗ[k] M) :
    M ⊗[k] R →ₗ[k] M := l.comp (TensorProduct.comm k M R).toLinearMap

/-- Ordinary degree-three Hochschild differential on the invariant algebra. -/
def ordinaryThree : OrdinaryThree B k →ₗ[k] OrdinaryTwo B k :=
  T (T (invMulLinear B k) I) I - T (invRight B k R) I + invRight B k (R ⊗[k] R) -
    invCyclic B k (invExtend B k (invExtend B k (invMulLinear B k)))

/-- Ordinary degree-four Hochschild differential on the invariant algebra. -/
def ordinaryFour : OrdinaryFour B k →ₗ[k] OrdinaryThree B k :=
  let d₀ : OrdinaryFour B k →ₗ[k] OrdinaryThree B k := T (T (T (invMulLinear B k) I) I) I
  let d₁ : OrdinaryFour B k →ₗ[k] OrdinaryThree B k := T (T (invRight B k R) I) I
  let d₂ : OrdinaryFour B k →ₗ[k] OrdinaryThree B k := T (invRight B k (R ⊗[k] R)) I
  let d₃ : OrdinaryFour B k →ₗ[k] OrdinaryThree B k := invRight B k (OrdinaryTwo B k)
  let d₄ : OrdinaryFour B k →ₗ[k] OrdinaryThree B k :=
    invCyclic B k (invExtend B k (invExtend B k (invExtend B k (invMulLinear B k))))
  { toFun := fun x => d₀ x - d₁ x + d₂ x - d₃ x + d₄ x
    map_add' := fun x y => by simp only [map_add]; abel
    map_smul' := fun r x => by simp only [map_smul, RingHom.id_apply, smul_sub, smul_add] }

theorem ordinaryThree_comp_ordinaryFour :
    (ordinaryThree B k).comp (ordinaryFour B k) = 0 := by
  ext a b c d e
  simp [ordinaryFour, ordinaryThree, invRight, invExtend, invCyclic, invMul_assoc]
  abel

variable [RightRigidCategory C] (p : PivotalStructure C)

theorem compareThree_boundary :
    (boundaryThree p B k).comp (compareThree B k) =
      (compareTwo B k).comp (ordinaryThree B k) := by
  ext a b c d
  simp [compareThree, compareTwo, ordinaryThree, invRight, invExtend, invCyclic,
    boundaryThree, b₃, cyclic, rotate_pair, pair_left, right_pair, extend_pair, invMul]

theorem compareFour_boundary :
    (boundaryFour p B k).comp (compareFour B k) =
      (compareThree B k).comp (ordinaryFour B k) := by
  ext a b c d e
  simp [compareFour, compareThree, compareTwo, ordinaryFour, invRight, invExtend, invCyclic,
    boundaryFour, b₄, cyclic, rotate_pair, pair_left, right_pair, extend_pair, invMul]

end CatLib.Frobenius.Hochschild
