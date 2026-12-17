/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:04:43 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.ExteriorForms
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! # Matrix coefficients of an exterior tensor product of fibers

The shuffle groups the two covectors together and the two vectors
together. The perfect tensor-product pairing is used on individual
finite-dimensional fibers. The coefficient coalgebra can be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Opposite Module TensorProduct
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C D : Type*} [Category* C] [Category* D]
  (F : C ⥤ ModuleCat.{u} k) (G : D ⥤ ModuleCat.{u} k)

/-- The exterior tensor product of two vector-valued functors. -/
abbrev exterior := F.prod G ⋙ tensor (ModuleCat k)

/-- The pure tensors span both the dual fiber and the primal fiber. -/
theorem tensorPair_ext {V W X Y R : Type u}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup R] [Module k R] (f g : Dual k (V ⊗[k] W) ⊗[k] (X ⊗[k] Y) →ₗ[k] R)
    (h : ∀ φ ψ x y, f (dualDistribEquiv k V W (φ ⊗ₜ[k] ψ) ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      g (dualDistribEquiv k V W (φ ⊗ₜ[k] ψ) ⊗ₜ[k] (x ⊗ₜ[k] y))) : f = g := by
  apply TensorProduct.ext'
  intro a z
  obtain ⟨a, rfl⟩ := (dualDistribEquiv k V W).surjective a
  induction a using TensorProduct.inductionOn with
  | tmul φ ψ =>
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact h _ _ _ _
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  | add a b ha hb => simp only [map_add, add_tmul, ha, hb]

variable [∀ X, FiniteDimensional k (F.obj X)] [∀ Y, FiniteDimensional k (G.obj Y)]

/-- Identify the product of the two coefficient spaces with the coefficient
space of the exterior product at the same pair of objects. -/
def coefficientShuffle (X : C) (Y : D) :
    ((Dual k (F.obj X) ⊗[k] F.obj X) ⊗[k] (Dual k (G.obj Y) ⊗[k] G.obj Y)) ≃ₗ[k]
      (Dual k ((exterior F G).obj (X, Y)) ⊗[k] (exterior F G).obj (X, Y)) :=
  tensorTensorTensorComm k _ _ _ _ ≪≫ₗ
    TensorProduct.congr (dualDistribEquiv k (F.obj X) (G.obj Y)) (LinearEquiv.refl k _)

@[simp] theorem coefficientShuffle_tmul (X : C) (Y : D) (φ x ψ y) :
    coefficientShuffle F G X Y ((φ ⊗ₜ[k] x) ⊗ₜ[k] (ψ ⊗ₜ[k] y)) =
      dualDistribEquiv k (F.obj X) (G.obj Y) (φ ⊗ₜ[k] ψ) ⊗ₜ[k] (x ⊗ₜ[k] y) := rfl

/-- Pull a decomposable covector back along an exterior pair of maps. -/
theorem pureDual_map {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (φ ψ) :
    (((exterior F G).map (f ×ₘ g)).hom.dualMap
      (dualDistribEquiv k (F.obj X') (G.obj Y') (φ ⊗ₜ[k] ψ))) =
        dualDistribEquiv k (F.obj X) (G.obj Y)
          (((F.map f).hom.dualMap φ) ⊗ₜ[k] ((G.map g).hom.dualMap ψ)) :=
  TensorProduct.ext' (fun _ _ => rfl)

variable [HasCoend (bifunctor F)] [HasCoend (bifunctor G)]

/-- The candidate coefficient map for the exterior product. -/
def exteriorι (P : C × D) : ((bifunctor (exterior F G)).obj (op P)).obj P ⟶
    ModuleCat.of k (Coend F ⊗[k] Coend G) :=
  ModuleCat.ofHom ((TensorProduct.map (coend.ι (bifunctor F) P.1).hom
    (coend.ι (bifunctor G) P.2).hom).comp (coefficientShuffle F G P.1 P.2).symm.toLinearMap)

theorem exteriorι_pure (X : C) (Y : D) (φ x ψ y) :
    (exteriorι F G (X,Y)).hom
      (dualDistribEquiv k (F.obj X) (G.obj Y) (φ ⊗ₜ[k] ψ) ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      coeff F X φ x ⊗ₜ[k] coeff G Y ψ y := by
  rw [← coefficientShuffle_tmul]
  change TensorProduct.map _ _ ((coefficientShuffle F G X Y).symm ((coefficientShuffle F G X Y) _)) = _
  rw [LinearEquiv.symm_apply_apply, map_tmul]
  rfl

/-- The coend relations hold separately, hence also for a pair of maps. -/
def exteriorCowedge : Cowedge (bifunctor (exterior F G)) :=
  Cowedge.mk _ (exteriorι F G) (by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f,g⟩
    apply ModuleCat.hom_ext
    apply tensorPair_ext (V := F.obj X') (W := G.obj Y') (X := F.obj X) (Y := G.obj Y)
    intro φ ψ x y
    symm
    change (exteriorι F G (X',Y')).hom
      (dualDistribEquiv k (F.obj X') (G.obj Y') (φ ⊗ₜ[k] ψ) ⊗ₜ[k] ((F.map f).hom x ⊗ₜ[k] (G.map g).hom y)) =
      (exteriorι F G (X,Y)).hom ((((exterior F G).map (f ×ₘ g)).hom.dualMap
        (dualDistribEquiv k (F.obj X') (G.obj Y') (φ ⊗ₜ[k] ψ))) ⊗ₜ[k] (x ⊗ₜ[k] y))
    rw [pureDual_map, exteriorι_pure, exteriorι_pure, relation F f, relation G g])

end CatLib.MatrixCoefficient
