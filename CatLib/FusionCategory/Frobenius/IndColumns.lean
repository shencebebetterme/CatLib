/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:15:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndAlgebra
public import CatLib.FusionCategory.Frobenius.ColumnProduct
public import Mathlib.CategoryTheory.Preadditive.LiftToFinset

/-! # Finite points of a countable sum of representables

Compactness identifies the columns of the ind-algebra with the direct
sums used in the finite generation and localization proofs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits IndTensor CoproductsFromFiniteFiltered
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

variable {C : Type} [SmallCategory C]
local notation "J" => Ind.yoneda (C := C)

section Direct
variable [Abelian C] (k : Type*) [Field k] [Linear k C] (A : ℕ → C) (U : C)
local notation "Y" => fun i : ℕ => Ind.yoneda.obj (A i)
local notation "H" => fun i : ℕ => (U ⟶ A i)

def sumMap : DirectSum ℕ (H) →ₗ[k] ((J).obj U ⟶ ∐ (Y)) :=
  DirectSum.toModule k ℕ _ fun i =>
    (Linear.rightComp k _ (Sigma.ι (Y) i)).comp ((J).mapLinearMap k)

theorem sumMap_of (i : ℕ) (f : U ⟶ A i) :
    sumMap k A U (DirectSum.of (H) i f) = (J).map f ≫ Sigma.ι (Y) i :=
  by
    rw [sumMap, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    rfl

theorem sumMap_proj (x : DirectSum ℕ (H)) (i : ℕ) :
    sumMap k A U x ≫ Sigma.π (Y) i = (J).map (x i) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [Preadditive.add_comp, hx, hy]
  | of j f =>
    rw [sumMap_of, Category.assoc]
    by_cases h : j = i
    · subst j
      simp
    · rw [Sigma.ι_π_of_ne _ h, comp_zero, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), Functor.map_zero]

theorem sumMap_bijective : Function.Bijective (sumMap k A U) := by
  constructor
  · intro x y h
    ext i
    apply (J).map_injective
    rw [← sumMap_proj k, ← sumMap_proj k, h]
  · intro f
    let := IndTensor.compact U
    obtain ⟨S, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (isColimitFiniteSubproductsCocone (Y)) f
    rw [← hg, finiteSubcoproductsCocone_ι_app_eq_sum, Preadditive.comp_sum]
    apply (LinearMap.mem_range).mp
    apply Submodule.sum_mem
    intro a _
    rw [← Category.assoc]
    refine ⟨DirectSum.of (H) a.1.as ((J).preimage (g ≫ Sigma.π _ a)), ?_⟩
    rw [sumMap_of, Functor.map_preimage]
    rfl

/-- The finite-point identification, linear in the ambient scalar field. -/
def sumEquiv : DirectSum ℕ (H) ≃ₗ[k] ((J).obj U ⟶ ∐ (Y)) :=
  LinearEquiv.ofBijective _ (sumMap_bijective k A U)

end Direct

variable [FusionCategory ℂ C] [BraidedCategory C] (X : C)

/-- Columns of the actual ind-object. -/
def columnsEquiv (U : C) : ColumnModule X U ≃ₗ[ℂ] ((J).obj U ⟶ total X) :=
  sumEquiv ℂ (obj X) U

theorem columnsEquiv_of {U : C} {n : ℕ} (f : U ⟶ obj X n) :
    columnsEquiv X U (DirectSum.of (columns X U) n f) = (J).map f ≫ incl X n :=
  sumMap_of ℂ (obj X) U n f

theorem columnsEquiv_precomp {U V : C} (u : U ⟶ V) (f : ColumnModule X V) :
    columnsEquiv X U (precomp X u f) = (J).map u ≫ columnsEquiv X V f := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, Preadditive.comp_add]
  | of n f => rw [precomp_of, columnsEquiv_of, columnsEquiv_of, Functor.map_comp, Category.assoc]

/-- The categorical product of finite points is the product of their
columns, including arbitrary finite sums of homogeneous morphisms. -/
theorem columnsEquiv_product {U V : C} (f : ColumnModule X U) (g : ColumnModule X V) :
    columnsEquiv X (U ⊗ V) (columnProduct X U V f g) =
      IndTensor.pair (columnsEquiv X U f) (columnsEquiv X V g) ≫ productMap X := by
  have eq (a : (J).obj U ⟶ total X) (b : (J).obj V ⟶ total X) :
      IndTensor.pair a b = IndTensor.pair (𝟙 ((J).obj U)) (𝟙 ((J).obj V)) ≫ (a ⊗ₘ b) := by
    change _ = _ ≫ push a b
    rw [pair_push, Category.id_comp, Category.id_comp]
  induction f using DirectSum.induction_on with
  | zero => rw [eq]; simp
  | add x y hx hy =>
    rw [eq, map_add, LinearMap.add_apply, map_add, hx, hy, map_add,
      MonoidalPreadditive.add_tensor, Preadditive.comp_add, Preadditive.add_comp, ← eq, ← eq]
  | of i f =>
    induction g using DirectSum.induction_on with
    | zero => rw [eq]; simp
    | add x y hx hy =>
      rw [eq, map_add, map_add, hx, hy, map_add, MonoidalPreadditive.tensor_add,
        Preadditive.comp_add, Preadditive.add_comp, ← eq, ← eq]
    | of j g =>
      rw [columnProduct_of, columnsEquiv_of, columnsEquiv_of, columnsEquiv_of,
        Functor.map_comp, Category.assoc, ← IndTensor.pair_pre_assoc, pair_productMap]

theorem columnsEquiv_one :
    columnsEquiv X (𝟙_ C) 1 = unitMap X :=
  columnsEquiv_of X (π X 0)

/-- The action by R is multiplication in the ind-algebra with the unit
constraint on the source. -/
theorem columnsEquiv_smul {U : C} (r : InvariantAlgebra X) (f : ColumnModule X U) :
    columnsEquiv X U (r • f) = (J).map (λ_ U).inv ≫
      IndTensor.pair (columnsEquiv X (𝟙_ C) r) (columnsEquiv X U f) ≫ productMap X := by
  rw [← columnsEquiv_product, ← columnsEquiv_precomp]
  apply congrArg (columnsEquiv X U)
  induction r using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_smul, map_add, LinearMap.add_apply, map_add, hx, hy]
  | of i r =>
    induction f using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]
    | of j f =>
      change DirectSum.of (invariants X) i r • DirectSum.of (columns X U) j f =
        precomp X (λ_ U).inv (columnProduct X (𝟙_ C) U
          (DirectSum.of (columns X (𝟙_ C)) i r) (DirectSum.of (columns X U) j f))
      rw [of_smul_of, columnProduct_of, precomp_of]
      rfl

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
