/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:32:04 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Crossing

/-! # Objects of the relative center associated to comodules
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open FiniteRightComodule
local notation "M" => FiniteRightComodule k (Coopposite H)
local notation "Z" => RelativeCenter (forgetFinite k H)
variable (V : FiniteRightComodule k (Coopposite H)) (X Y : FiniteModuleRep k H)

/-- The canonical crossing of a comodule with a representation. -/
def crossIso : space k H V ⊗ (U).obj X ≅ (U).obj X ⊗ space k H V :=
  InducedCategory.isoMk (cross k H V X).toModuleIso

/-- A left comodule as a central object for the forgetful functor. -/
def central : Z :=
  ⟨space k H V, {
    β X := crossIso k H V X
    naturality := by
      intro X Y f
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      exact cross_natural k H V X Y f
    monoidal := by
      intro X Y
      have m : (Functor.Monoidal.μIso (U) X Y).hom = 𝟙 ((U).obj X ⊗ (U).obj Y) := rfl
      erw [m, whiskerLeft_id, id_whiskerRight, id_comp, comp_id]
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro v t
      change X.V ⊗[k] Y.V at t
      induction t with
      | tmul x y => exact cross_tensor k H V X Y v x y
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht] }⟩

theorem coefficient_central (v : V.obj) :
    coefficient k H (central k H V) v = V.leftCoaction.coact v := by
  change cross k H V (L) (v ⊗ₜ[k] (1 : H)) = _
  have h : (regular k H).eval (1 : H) = (LinearMap.id : H →ₗ[k] H) :=
    LinearMap.ext fun x => mul_one (x : H)
  rw [cross_tmul, h]
  simp
  rfl

end CatLib.DavydovYetter.Hopf
