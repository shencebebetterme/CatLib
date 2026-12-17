/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:11:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColumnProduct
public import CatLib.FusionCategory.Frobenius.HochschildComparison
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Ordered Hochschild chains on the braid coinvariants

Separate the coefficient slot, on which the invariant algebra acts. For
any ordered family of remaining slots, the space of invariant tensors is
the column module for the left dual of their product. Summing over the
degrees of these slots preserves finite support. The first Hochschild
boundary is linear over the invariant algebra by bilinearity of the
column product. Its two terms use opposite orders of multiplication,
related by pivotal rotation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Ordered
open CategoryTheory MonoidalCategory BraidCoinvariants Hochschild
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
attribute [local instance] BraidCoinvariants.scalarTower_columns

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) {U V : C} {a b : ℕ}

local notation "R" => InvariantAlgebra X
local notation "M" => ColumnModule X
local notation "B" => obj X
local notation "ι" => DirectSum.of

omit [BraidedCategory C] in
/-- A column on the left dual is precisely an invariant tensor with
the original object in the last slot. -/
def closeLast (U V : C) : ((ᘁV : C) ⟶ U) ≃ₗ[ℂ] (𝟙_ C ⟶ U ⊗ V) :=
  (show ((ᘁV : C) ⟶ U) ≃ₗ[ℂ] (𝟙_ C ⊗ (ᘁV : C) ⟶ U) from
    { toFun := fun f => (λ_ _).hom ≫ f
      invFun := fun f => (λ_ _).inv ≫ f
      left_inv := by intro f; simp
      right_inv := by intro f; simp
      map_add' := by intro f g; rw [Preadditive.comp_add]
      map_smul' := by intro c f; rw [Linear.comp_smul]; rfl }).trans
    (tensorRightHomLinearEquiv ℂ (𝟙_ C) (ᘁV : C) V U)

omit [BraidedCategory C] in
theorem closeLast_apply (f : (ᘁV : C) ⟶ U) :
    closeLast U V f = η_ (ᘁV : C) V ≫ f ▷ V := by
  change (ρ_ _).inv ≫ _ ◁ η_ (ᘁV : C) V ≫ (α_ _ _ _).inv ≫ ((λ_ _).hom ≫ f) ▷ V = _
  monoidal

/-- The coefficient module indexed by a family of remaining tensor words. -/
abbrev Chains {I : Type*} (Y : I → C) := DirectSum I fun i => M (ᘁ(Y i))

abbrev C₀ := InvariantAlgebra X
abbrev C₁ := Chains X (obj X)
abbrev C₂ := Chains X (fun i : ℕ × ℕ => B i.1 ⊗ B i.2)
abbrev C₃ := Chains X (fun i : ℕ × ℕ × ℕ => (B i.1 ⊗ B i.2.1) ⊗ B i.2.2)
abbrev C₄ := Chains X (fun i : ℕ × ℕ × ℕ × ℕ => ((B i.1 ⊗ B i.2.1) ⊗ B i.2.2.1) ⊗ B i.2.2.2)

def chainOne (f : 𝟙_ C ⟶ B a ⊗ B b) : C₁ X :=
  ι (fun j => M (ᘁ(B j))) b (ι (columns X (ᘁ(B b))) a ((closeLast _ _).symm f))

def taut (b : ℕ) : M (B b) := ι (columns X (B b)) b (𝟙 _)

variable (p : PivotalStructure C)

/-- The first boundary on the summand of second degree `b`. -/
def faceDifference (b : ℕ) : M (ᘁ(B b)) →ₗ[R] R :=
  (columnPairing X (η_ (ᘁ(B b)) (B b))).flip (taut X b) -
    columnPairing X (rotateForm p _ _ (η_ (ᘁ(B b)) (B b))) (taut X b)

def boundaryOne : C₁ X →ₗ[R] C₀ X := DirectSum.toModule R ℕ _ (faceDifference X p)

theorem boundaryOne_chainOne (f : 𝟙_ C ⟶ B a ⊗ B b) :
    boundaryOne X p (chainOne X f) =
      ι (invariants X) (a+b) (f ≫ mul X a b) -
        ι (invariants X) (b+a) (rotateForm p _ _ f ≫ mul X b a) := by
  have e : η_ (ᘁ(B b) : C) (B b) ≫ ((closeLast _ _).symm f) ▷ B b = f := by
    rw [← closeLast_apply, LinearEquiv.apply_symm_apply]
  have d := rotateForm_natural_first p ((closeLast _ _).symm f) (η_ (ᘁ(B b) : C) (B b))
  rw [e] at d
  rw [chainOne, boundaryOne, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, faceDifference,
    LinearMap.sub_apply, LinearMap.flip_apply, taut, columnPairing_of, columnPairing_of,
    tensorHom_id, id_tensorHom, ← Category.assoc, e, ← Category.assoc, ← d]

/-- The chain with first slot the unit and second slot a single invariant. -/
def insertUnitAt (b : ℕ) : invariants X b →ₗ[ℂ] C₁ X where
  toFun y := chainOne X (a := 0) (b := b) (pair (π X 0) y)
  map_add' y z := by
    simp only [chainOne, pair, MonoidalPreadditive.tensor_add, Preadditive.comp_add, map_add]
  map_smul' c y := by
    simp only [chainOne, pair, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, map_smul, DirectSum.of_smul ℂ, RingHom.id_apply]

def insertUnit : R →ₗ[ℂ] C₁ X := DirectSum.toModule ℂ ℕ _ (insertUnitAt X)

def compareOne : R ⊗[ℂ] R →ₗ[R] C₁ X := (insertUnit X).liftBaseChange R

theorem compareOne_tmul (x y : R) : compareOne X (x ⊗ₜ[ℂ] y) = x • insertUnit X y := rfl

theorem insertUnit_of (y : invariants X b) :
    insertUnit X (ι (invariants X) b y) = chainOne X (a := 0) (b := b) (pair (π X 0) y) :=
  DirectSum.toModule_lof ℂ b y

omit [BraidedCategory C] in
theorem closeLast_pair (y : 𝟙_ C ⟶ V) (x : 𝟙_ C ⟶ U) :
    (closeLast _ _).symm (pair x y) =
      (closeLast _ _).symm (pair (𝟙 (𝟙_ C)) y) ≫ x := by
  apply (closeLast U V).injective
  rw [LinearEquiv.apply_symm_apply, closeLast_apply, comp_whiskerRight, ← Category.assoc,
    ← closeLast_apply, LinearEquiv.apply_symm_apply, pair_left, Category.id_comp]

/-- The comparison includes precisely the separated invariant tensors,
in the order of the ordinary tensor product. -/
theorem compareOne_of (x : invariants X a) (y : invariants X b) :
    compareOne X (ι (invariants X) a x ⊗ₜ[ℂ] ι (invariants X) b y) =
      chainOne X (a := a) (b := b) (pair x y) := by
  rw [compareOne_tmul, insertUnit_of, chainOne, chainOne, ← DirectSum.of_smul,
    of_smul_of, closeLast_pair y (π X 0), ← comp_act, act_unit_right, ← closeLast_pair]
  rfl

/-- The usual boundary of the commutative invariant ring is zero, and
the categorical boundary kills the comparison map. -/
theorem boundaryOne_compareOne : (boundaryOne X p).comp (compareOne X) = 0 := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add, h, k, map_add]
  | tmul x y =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add _ _ h k => rw [TensorProduct.add_tmul, map_add, h, k, map_add]
    | of a x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add _ _ h k => rw [TensorProduct.tmul_add, map_add, h, k, map_add]
      | of b y =>
        rw [LinearMap.comp_apply, compareOne_of, boundaryOne_chainOne, rotate_pair,
          LinearMap.zero_apply, sub_eq_zero]
        apply of_eq_of_cast X (Nat.add_comm a b)
        simpa only [pair, act, Category.assoc] using act_comm X x y

/-- In degree zero the ordinary complex already exhausts the cycles.
Every class is represented by an ordinary invariant. -/
abbrev H₀ := C₀ X ⧸ LinearMap.range (boundaryOne X p)

def compareZero : R →ₗ[R] H₀ X p := (LinearMap.range (boundaryOne X p)).mkQ

theorem compareZero_surjective : Function.Surjective (compareZero X p) :=
  Submodule.mkQ_surjective _

theorem finite_H₀ : Module.Finite R (H₀ X p) := by
  infer_instance

/-- Restore the invariant-tensor presentation in each ordered homogeneous
component. No completion or infinite products of columns are involved. -/
def invariantEquiv {I : Type*} (Y : I → C) :
    Chains X Y ≃ₗ[ℂ] DirectSum I fun i => DirectSum ℕ fun a => (𝟙_ C ⟶ B a ⊗ Y i) :=
  DirectSum.congrLinearEquiv fun i =>
    DirectSum.congrLinearEquiv fun a => closeLast (B a) (Y i)

theorem chainOne_induction {P : C₁ X → Prop} (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (h : ∀ a b (f : 𝟙_ C ⟶ B a ⊗ B b), P (chainOne X (a := a) (b := b) f))
    (z : C₁ X) : P z := by
  induction z using DirectSum.induction_on with
  | zero => exact h0
  | add _ _ j k => exact ha _ _ j k
  | of b x =>
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact h0
    | add _ _ j k => rw [map_add]; exact ha _ _ j k
    | of a f =>
      have e := h a b (closeLast _ _ f)
      rwa [chainOne, LinearEquiv.symm_apply_apply] at e

end CatLib.Frobenius.Ordered
