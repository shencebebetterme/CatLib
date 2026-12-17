/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:53:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantLocalization
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Multiplication of columns over the invariant algebra

Multiplication of homogeneous braid coinvariants gives an invariant-algebra
bilinear product on column modules. Precomposition by a copairing produces
the invariant-valued pairing of §2.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory BraidedCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) {U V W : C} {a b c : ℕ}

local notation "R" => InvariantAlgebra X
local notation "M" => ColumnModule X
local notation "ι" => DirectSum.of

theorem of_eq_of_cast {f : columns X U a} {g : columns X U b} (e : a = b)
    (h : f ≫ eqToHom (congrArg (obj X) e) = g) :
    ι (columns X U) a f = ι (columns X U) b g := by
  subst b
  rw [eqToHom_refl, Category.comp_id] at h
  rw [h]

@[simp] theorem precomp_of (u : U ⟶ V) (f : columns X V a) :
    precomp X u (ι (columns X V) a f) = ι (columns X U) a (u ≫ f) := by
  change DirectSum.map (α := columns X V) (β := columns X U)
    (fun i => Preadditive.leftComp (obj X i) u) _ = _
  rw [DirectSum.map_of]
  rfl

def columnMul (f : columns X U a) (g : columns X V b) : columns X (U ⊗ V) (a+b) :=
  (f ⊗ₘ g) ≫ mul X a b

theorem columnMul_act (r : invariants X a) (f : columns X U b) (g : columns X V c) :
    columnMul X (act X r f) g ≫ eqToHom (congrArg (obj X) (Nat.add_assoc a b c)) =
      act X r (columnMul X f g) := by
  rw [columnMul, act, tensorHom_def' _ g]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, mul_assoc]
  rw [← MonoidalCategory.tensorHom_def_assoc, associator_naturality_assoc]
  rw [act, columnMul, tensorHom_def r, tensorHom_def r]
  monoidal

theorem columnMul_braid (f : columns X U a) (g : columns X V b) :
    columnMul X f g ≫ eqToHom (congrArg (obj X) (Nat.add_comm a b)) =
      (β_ U V).hom ≫ columnMul X g f := by
  rw [columnMul, columnMul, Category.assoc, ← braiding_mul, braiding_naturality_assoc]

def productAdd (U V : C) : M U →+ M V →+ M (U ⊗ V) :=
  DirectSum.toAddMonoid fun i =>
    { toFun := fun f => DirectSum.toAddMonoid fun j =>
        { toFun := fun g => ι (columns X (U ⊗ V)) (i+j) (columnMul X f g)
          map_zero' := by simp [columnMul]
          map_add' := by
            intro g h
            simp [columnMul, MonoidalPreadditive.tensor_add] }
      map_zero' := by
        apply DirectSum.addHom_ext
        intro j g
        simp [columnMul]
      map_add' := by
        intro f h
        apply DirectSum.addHom_ext
        intro j g
        simp [columnMul, MonoidalPreadditive.add_tensor] }

theorem productAdd_of (f : columns X U a) (g : columns X V b) :
    productAdd X U V (ι (columns X U) a f) (ι (columns X V) b g) =
      ι (columns X (U ⊗ V)) (a+b) (columnMul X f g) := by
  simp [productAdd]

theorem productAdd_braid (f : M U) (g : M V) :
    productAdd X U V f g = precomp X (β_ U V).hom (productAdd X V U g f) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ h h' => rw [map_add, AddMonoidHom.add_apply, h, h', map_add, map_add]
  | of a f =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add _ _ h h' => rw [map_add, h, h', map_add, AddMonoidHom.add_apply, map_add]
    | of b g =>
      rw [productAdd_of, productAdd_of, precomp_of]
      exact of_eq_of_cast X (Nat.add_comm a b) (columnMul_braid X f g)

theorem productAdd_smul (r : R) (f : M U) (g : M V) :
    productAdd X U V (r • f) g = r • productAdd X U V f g := by
  induction r using DirectSum.induction_on with
  | zero => simp
  | add _ _ h h' => rw [add_smul, map_add, AddMonoidHom.add_apply, h, h', add_smul]
  | of a r =>
    induction f using DirectSum.induction_on with
    | zero => simp
    | add _ _ h h' =>
      rw [smul_add, map_add, AddMonoidHom.add_apply, h, h', map_add, AddMonoidHom.add_apply, smul_add]
    | of b f =>
      induction g using DirectSum.induction_on with
      | zero => simp
      | add _ _ h h' => rw [map_add, h, h', map_add, smul_add]
      | of c g =>
        rw [of_smul_of, productAdd_of, productAdd_of, of_smul_of]
        exact of_eq_of_cast X (Nat.add_assoc a b c) (columnMul_act X r f g)

/-- Product of two column modules, linear over the invariant algebra
in each variable. -/
def columnProduct (U V : C) : M U →ₗ[R] M V →ₗ[R] M (U ⊗ V) :=
  LinearMap.mk₂ R (fun f g => productAdd X U V f g)
    (fun f h g => by rw [map_add, AddMonoidHom.add_apply])
    (productAdd_smul X)
    (fun f g h => map_add _ _ _)
    (fun r f g => by
      rw [productAdd_braid X f (r • g), productAdd_smul, map_smul, ← productAdd_braid])

@[simp] theorem columnProduct_of (f : columns X U a) (g : columns X V b) :
    columnProduct X U V (ι (columns X U) a f) (ι (columns X V) b g) =
      ι (columns X (U ⊗ V)) (a+b) ((f ⊗ₘ g) ≫ mul X a b) :=
  productAdd_of X f g

theorem columnProduct_braid (f : M U) (g : M V) :
    columnProduct X U V f g = precomp X (β_ U V).hom (columnProduct X V U g f) :=
  productAdd_braid X f g

theorem columnProduct_naturality {U' V' : C} (u : U' ⟶ U) (v : V' ⟶ V) (f : M U) (g : M V) :
    columnProduct X U' V' (precomp X u f) (precomp X v g) =
      precomp X (u ⊗ₘ v) (columnProduct X U V f g) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | of a f =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add _ _ h h' => simp only [map_add, h, h']
    | of b g => rw [precomp_of, precomp_of, columnProduct_of, columnProduct_of,
        precomp_of, tensorHom_comp_tensorHom_assoc]

theorem columnProduct_assoc (f : M U) (g : M V) (h : M W) :
    columnProduct X (U ⊗ V) W (columnProduct X U V f g) h =
      precomp X (α_ U V W).hom (columnProduct X U (V ⊗ W) f (columnProduct X V W g h)) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ j k => simp only [map_add, LinearMap.add_apply, j, k]
  | of a f =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add _ _ j k => simp only [map_add, LinearMap.add_apply, j, k]
    | of b g =>
      induction h using DirectSum.induction_on with
      | zero => simp
      | add _ _ j k => simp only [map_add, j, k]
      | of c h =>
        rw [columnProduct_of, columnProduct_of, columnProduct_of, columnProduct_of, precomp_of]
        apply of_eq_of_cast X (Nat.add_assoc a b c)
        rw [← tensorHom_comp_whiskerRight_assoc, Category.assoc, Category.assoc,
          mul_assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

theorem columnProduct_unit (f : M U) :
    columnProduct X (𝟙_ C) U 1 f = precomp X (λ_ U).hom f := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ h h' => simp only [map_add, h, h']
  | of a f =>
    change columnProduct X (𝟙_ C) U (ι (columns X (𝟙_ C)) 0 (π X 0)) _ = _
    rw [columnProduct_of, precomp_of]
    apply of_eq_of_cast X (Nat.zero_add a)
    apply (cancel_epi (λ_ U).inv).mp
    rw [Iso.inv_hom_id_assoc, ← Category.assoc]
    exact act_unit X f

/-- Pairing induced by multiplication and a copairing of test objects. -/
def columnPairing (t : 𝟙_ C ⟶ U ⊗ V) : M U →ₗ[R] M V →ₗ[R] R :=
  (columnProduct X U V).compr₂ (precomp X t)

@[simp] theorem columnPairing_of (t : 𝟙_ C ⟶ U ⊗ V) (f : columns X U a) (g : columns X V b) :
    columnPairing X t (ι (columns X U) a f) (ι (columns X V) b g) =
      ι (invariants X) (a+b) (t ≫ (f ⊗ₘ g) ≫ mul X a b) := by
  change precomp X t (columnProduct X U V _ _) = _
  rw [columnProduct_of, precomp_of]

end CatLib.Frobenius.BraidCoinvariants
