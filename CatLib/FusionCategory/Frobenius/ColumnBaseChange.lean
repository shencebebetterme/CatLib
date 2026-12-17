/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:02:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArbitraryLocalization
public import Mathlib.RingTheory.Localization.BaseChange

/-! # Base change on all column modules

The column product and its structural identities extend to an arbitrary
commutative algebra over the invariant algebra. At a localization the
degree-one comparison is invertible whenever the localized maps are.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

namespace BaseColumns
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (L : Type*) [CommRing L] [Algebra (InvariantAlgebra X) L]
    {U V W : C}

local notation "R" => InvariantAlgebra X
local notation "M" => ColumnModule X
local notation "T" => fun Y => L ⊗[R] (M Y)

def map (f : U ⟶ V) : (T) V →ₗ[L] (T) U :=
  LinearMap.baseChange L (precomp X f)

@[simp] theorem map_tmul (f : U ⟶ V) (a : L) (x : M V) :
    map X L f (a ⊗ₜ[R] x) = a ⊗ₜ[R] precomp X f x := rfl

def product (U V : C) : (T) U →ₗ[L] (T) V →ₗ[L] (T) (U ⊗ V) :=
  ((LinearMap.baseChangeHom R L _ _).comp (columnProduct X U V)).liftBaseChange L

@[simp] theorem product_tmul (a b : L) (f : M U) (g : M V) :
    product X L U V (a ⊗ₜ[R] f) (b ⊗ₜ[R] g) = (a*b) ⊗ₜ[R] columnProduct X U V f g := by
  change a • (b ⊗ₜ[R] columnProduct X U V f g) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

theorem naturality {U' V' : C} (u : U' ⟶ U) (v : V' ⟶ V) (f : (T) U) (g : (T) V) :
    product X L U' V' (map X L u f) (map X L v g) =
      map X L (u ⊗ₘ v) (product X L U V f g) := by
  induction f using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a f =>
    induction g using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, h, h']
    | tmul b g => simp only [map_tmul, product_tmul, columnProduct_naturality]

theorem assoc (f : (T) U) (g : (T) V) (h : (T) W) :
    product X L (U ⊗ V) W (product X L U V f g) h =
      map X L (α_ U V W).hom (product X L U (V ⊗ W) f (product X L V W g h)) := by
  induction f using TensorProduct.inductionOn with
  | add _ _ j k => simp only [map_add, LinearMap.add_apply, j, k]
  | tmul a f =>
    induction g using TensorProduct.inductionOn with
    | add _ _ j k => simp only [map_add, LinearMap.add_apply, j, k]
    | tmul b g =>
      induction h using TensorProduct.inductionOn with
      | add _ _ j k => simp only [map_add, j, k]
      | tmul c h => simp only [product_tmul, map_tmul, _root_.mul_assoc, columnProduct_assoc]

theorem braid (f : (T) U) (g : (T) V) :
    product X L U V f g = map X L (β_ U V).hom (product X L V U g f) := by
  induction f using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a f =>
    induction g using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul b g => rw [product_tmul, product_tmul, map_tmul, mul_comm, columnProduct_braid]

theorem unit (f : (T) U) :
    product X L (𝟙_ C) U (1 ⊗ₜ[R] 1) f = map X L (λ_ U).hom f := by
  induction f using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul a f => rw [product_tmul, map_tmul, one_mul, columnProduct_unit]

/-- Test the degree-one comparison on every multiplicity space. -/
def GeneratedFreely : Prop :=
  ∀ U : C, Function.Bijective ((degreeOne X U).baseChange L)

omit [Algebra (InvariantAlgebra X) L] in
theorem generatedFreely_of_localization (S : Submonoid R)
    (h : ∀ U : C, Function.Bijective (LocalizedModule.map S (degreeOne X U))) :
    GeneratedFreely X (Localization S) := by
  intro U
  let e := LocalizedModule.equivTensorProduct S (R ⊗[ℂ] (U ⟶ X))
  let d := LocalizedModule.equivTensorProduct S (M U)
  refine (e.bijective.of_comp_iff _).mp ?_
  have eq : (degreeOne X U).baseChange (Localization S) ∘ e =
      d ∘ LocalizedModule.map S (degreeOne X U) := by
    funext x
    induction x with | _ y s
    simp only [Function.comp_apply, e, d, LocalizedModule.equivTensorProduct_apply_mk,
      LocalizedModule.map_mk, LinearMap.baseChange_tmul]
  rw [eq]
  exact d.bijective.comp (h U)

variable [Algebra ℂ L] [IsScalarTower ℂ (InvariantAlgebra X) L]

/-- The free module comparison, expressed on `L`-linear combinations of
maps into `X`. -/
def comparison (U : C) : L ⊗[ℂ] (U ⟶ X) →ₗ[L] (T) U :=
  ((degreeOne X U).baseChange L).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℂ R L L (U ⟶ X)).symm.toLinearMap

@[simp] theorem comparison_tmul (a : L) (x : U ⟶ X) :
    comparison X L U (a ⊗ₜ[ℂ] x) = a ⊗ₜ[R] generatorColumn X U x := by
  simp [comparison, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]

theorem comparison_bijective (h : GeneratedFreely X L) (U : C) :
    Function.Bijective (comparison X L U) :=
  (h U).comp (TensorProduct.AlgebraTensorModule.cancelBaseChange ℂ R L L (U ⟶ X)).symm.bijective

theorem generator_precomp (u : U ⟶ V) (x : V ⟶ X) :
    precomp X u (generatorColumn X V x) = generatorColumn X U (u ≫ x) := by
  change precomp X u (DirectSum.of (columns X V) 1 (x ≫ (degreeOneIso X).inv)) =
    DirectSum.of (columns X U) 1 ((u ≫ x) ≫ (degreeOneIso X).inv)
  rw [precomp_of, Category.assoc]

end BaseColumns

end CatLib.Frobenius.BraidCoinvariants
