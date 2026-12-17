/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:13:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteResolution
public import CatLib.FusionCategory.Frobenius.IndTrace
public import CatLib.FusionCategory.Frobenius.OrderedChains

/-! # Trace of a finite free term over the invariant ring

The left invariant action gives the scalar action on any additive image
of a bimodule. On the trace of a free term it acts on the coefficient
slot, and the columns on the left dual of the middle object surject.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))

attribute [local instance] bimodPreadditive Rotation.trace_additive

def leftScalar (M : D) (r : R) : M ⟶ M := Invariant.leftEnd B M (scalarPoint X r)

theorem leftScalar_one (M : D) : leftScalar X M 1 = 𝟙 M := by
  apply Bimod.hom_ext
  change Invariant.left B M (scalarPoint X 1) = 𝟙 M.X
  rw [scalarPoint_one, Invariant.left_one]

theorem leftScalar_mul (M : D) (r s : R) :
    leftScalar X M (r * s) = leftScalar X M s ≫ leftScalar X M r := by
  rw [leftScalar, scalarPoint_mul]
  exact Bimod.hom_ext _ _ (Invariant.left_mul B M _ _)

theorem leftScalar_add (M : D) (r s : R) :
    leftScalar X M (r + s) = leftScalar X M r + leftScalar X M s := by
  rw [leftScalar, map_add]
  exact Bimod.hom_ext _ _ (Invariant.left_add B M _ _)

theorem leftScalar_zero (M : D) : leftScalar X M 0 = 0 := by
  have h := leftScalar_add X M 0 0
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem leftScalar_natural {M N : D} (f : M ⟶ N) (r : R) :
    leftScalar X M r ≫ f = f ≫ leftScalar X N r :=
  Invariant.leftEnd_natural B f _

/-- Scalar action on any additive image, including the trace and its derived functors. -/
@[instance_reducible] def imageModule (F : D ⥤ ModuleCat.{0} ℂ) [F.Additive] (M : D) :
    Module R (F.obj M) where
  smul r x := F.map (leftScalar X M r) x
  one_smul x := by change F.map (leftScalar X M 1) x = x; rw [leftScalar_one, F.map_id]; rfl
  mul_smul r s x := by
    change F.map (leftScalar X M (r * s)) x =
      F.map (leftScalar X M r) (F.map (leftScalar X M s) x)
    rw [leftScalar_mul, F.map_comp, ModuleCat.comp_apply]
  smul_zero r := map_zero (F.map (leftScalar X M r)).hom
  smul_add r x y := map_add (F.map (leftScalar X M r)).hom x y
  add_smul r s x := by
    change F.map (leftScalar X M (r + s)) x = _
    rw [leftScalar_add, F.map_add]
    rfl
  zero_smul x := by
    change F.map (leftScalar X M 0) x = 0
    rw [leftScalar_zero, F.map_zero]
    rfl

variable (V : C)
local notation "P" => freeBimod (total X) (Ind.yoneda.obj V)

/-- Closing a column on the dual leaves the middle object in the final slot. -/
def closeColumn : ColumnModule X (ᘁV) →ₗ[ℂ] (𝟙_ (Ind C) ⟶ B ⊗ (J).obj V) where
  toFun x := (J).map (η_ (ᘁV : C) V) ≫
    IndTensor.pair (columnsEquiv X (ᘁV) x) (𝟙 ((J).obj V))
  map_add' x y := by
    have h (z : (J).obj (ᘁV) ⟶ B) :
        IndTensor.pair z (𝟙 ((J).obj V)) =
          IndTensor.pair (𝟙 ((J).obj (ᘁV))) (𝟙 ((J).obj V)) ≫ z ▷ (J).obj V := by
      change _ = _ ≫ IndTensor.push z (𝟙 _)
      rw [IndTensor.pair_push, Category.id_comp, Category.id_comp]
    simp only [map_add, h, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
  map_smul' a x := by rw [map_smul, IndTensor.pair_smul_left, Linear.comp_smul]; rfl

theorem closeColumn_surjective : Function.Surjective (closeColumn X V) := by
  intro f
  obtain ⟨A,W,x,w,v,rfl⟩ := IndTensor.exists_pair (S := 𝟙_ C) (X := B) (Y := (J).obj V) f
  obtain ⟨a,rfl⟩ := (J).map_surjective w
  obtain ⟨u, hu⟩ := (Ordered.closeLast A V).surjective (v ≫ A ◁ a)
  rw [Ordered.closeLast_apply] at hu
  obtain ⟨g,hg⟩ := (columnsEquiv X (ᘁV)).surjective ((J).map u ≫ x)
  refine ⟨g, ?_⟩
  change (J).map (η_ (ᘁV : C) V) ≫ IndTensor.pair (columnsEquiv X (ᘁV) g) (𝟙 _) = _
  rw [hg, ← IndTensor.pair_pre_left, ← Category.assoc, ← Functor.map_comp, hu,
    Functor.map_comp, Category.assoc, IndTensor.pair_pre_right, Category.comp_id]

local notation "Reg" => Bimod.regular (Mon.mk (total X))

theorem closeColumn_smul (r : R) (x : ColumnModule X (ᘁV)) :
    closeColumn X V (r • x) =
      closeColumn X V x ≫ Invariant.left B Reg (scalarPoint X r) ▷ (J).obj V := by
  change (J).map (η_ (ᘁV : C) V) ≫ IndTensor.pair (columnsEquiv X (ᘁV) (r • x)) (𝟙 _) =
    ((J).map (η_ (ᘁV : C) V) ≫ IndTensor.pair (columnsEquiv X (ᘁV) x) (𝟙 _)) ≫ _
  rw [regular_left, outer_left, Category.assoc]
  change _ = _ ≫ _ ≫ IndTensor.push (Invariant.left B Reg (scalarPoint X r)) (𝟙 _)
  rw [IndTensor.pair_push, Category.comp_id]

variable (p : PivotalStructure C)

theorem trace_free_smul (r : R) (y : 𝟙_ (Ind C) ⟶ B ⊗ (J).obj V) :
    (coinvariant_trace_free p X ((J).obj V)).symm
        (y ≫ Invariant.left B Reg (scalarPoint X r) ▷ (J).obj V) =
      (indTrace p B).map (leftScalar X P r)
        ((coinvariant_trace_free p X ((J).obj V)).symm y) := by
  change (Submodule.Quotient.mk
    ((y ≫ Invariant.left B Reg (scalarPoint X r) ▷ (J).obj V) ≫ insert B _) :
    Rotation.traceSpace B (indRotation p) (P).actLeft (P).actRight) =
    Submodule.Quotient.mk ((y ≫ insert B _) ≫ Invariant.left B P (scalarPoint X r))
  rw [left_free, Category.assoc y (insert _ _), insert_natural, Category.assoc]

/-- Each term of the second resolution has finite trace over the invariant ring. -/
theorem trace_free_finite :
    letI := imageModule X (indTrace p B) P
    Module.Finite R ((indTrace p B).obj P) := by
  let := finite_columns_complex X (ᘁV)
  let := imageModule X (indTrace p B) P
  let e := (coinvariant_trace_free p X ((J).obj V)).symm
  let f : LinearMap («R» := R) (S := R) (RingHom.id R)
      (ColumnModule X (ᘁV)) ((indTrace p B).obj P) := by
    refine { toFun := fun x => e (closeColumn X V x)
             map_add' := fun x y => by rw [map_add, map_add]
             map_smul' := ?_ }
    intro r x
    rw [closeColumn_smul]
    exact trace_free_smul X V p r _
  exact Module.Finite.of_surjective («R» := R) (S := R) (σ := RingHom.id R)
    f (e.surjective.comp (closeColumn_surjective X V))

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
