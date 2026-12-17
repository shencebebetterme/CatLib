/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:43:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorAssociators
public import CatLib.FusionCategory.Frobenius.UnitComparison

/-! # Both unit constraints in the reversed exterior product -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Module Limits
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped NNReal Classical CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory k C] [FusionCategory k E]
    {I : Type} {L : I → C} {A B D : E}
    {T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E} [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj

namespace Exterior

variable (T) {u : FusionTree I} (e : u.obj L ≅ 𝟙_ C)

def unitIso : (leaf (u,u)).obj (line T L) ≅ 𝟙_ E :=
  (J).mapIso (e.prod e.mop) ≪≫ (εIso (J)).symm

variable {T} (x : Box T L A)
local notation "W" => layout T L (leaf (u,u))

theorem left_hom :
    ((W).tensor x).map x
      (e.hom ▷ (x.x.obj L) ≫ (λ_ (x.x.obj L)).hom)
      ((x.y.obj L) ◁ e.hom ≫ (ρ_ (x.y.obj L)).hom) =
      ((unitIso T e).hom ▷ A ≫ (λ_ A).hom) := by
  have h := congrArg Iso.hom (present_left (J) (e.prod e.mop) x.iso)
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,tensorIso_hom,Iso.refl_hom,
    tensorHom_id] at h
  exact h

theorem left_inv :
    x.map ((W).tensor x)
      ((λ_ (x.x.obj L)).inv ≫ e.inv ▷ (x.x.obj L))
      ((ρ_ (x.y.obj L)).inv ≫ (x.y.obj L) ◁ e.inv) =
      ((λ_ A).inv ≫ (unitIso T e).inv ▷ A) := by
  have h := congrArg Iso.inv (present_left (J) (e.prod e.mop) x.iso)
  simp only [Iso.trans_inv,Iso.symm_inv,Functor.mapIso_inv,tensorIso_inv,Iso.refl_inv,
    tensorHom_id,Category.assoc] at h
  exact h

theorem right_hom :
    (x.tensor W).map x
      ((x.x.obj L) ◁ e.hom ≫ (ρ_ (x.x.obj L)).hom)
      (e.hom ▷ (x.y.obj L) ≫ (λ_ (x.y.obj L)).hom) =
      (A ◁ (unitIso T e).hom ≫ (ρ_ A).hom) := by
  have h := congrArg Iso.hom (present_right (J) (e.prod e.mop) x.iso)
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,tensorIso_hom,Iso.refl_hom,
    id_tensorHom] at h
  exact h

theorem right_inv :
    x.map (x.tensor W)
      ((ρ_ (x.x.obj L)).inv ≫ (x.x.obj L) ◁ e.inv)
      ((λ_ (x.y.obj L)).inv ≫ e.inv ▷ (x.y.obj L)) =
      ((ρ_ A).inv ≫ A ◁ (unitIso T e).inv) := by
  have h := congrArg Iso.inv (present_right (J) (e.prod e.mop) x.iso)
  simp only [Iso.trans_inv,Iso.symm_inv,Functor.mapIso_inv,tensorIso_inv,Iso.refl_inv,
    id_tensorHom,Category.assoc] at h
  exact h

variable (T) {d : FusionTree I × FusionTree I → ℕ} {l : Lattice k L d}
    {w : AbsoluteValue k ℝ≥0} (h : SumFrame.Unitors u e l w)

include h in
theorem unitors : SumFrame.Unitors (leaf (u,u)) (unitIso T e) (lattice T l) w where
  left i := by
    let x := layout T L i
    rw [size,← left_hom e x]
    exact (((W).tensor x).map_le x l w _ _).trans
      (mul_le_one' (h.left x.x) (h.right x.y))
  leftInv i := by
    let x := layout T L i
    rw [size,← left_inv e x]
    exact (x.map_le ((W).tensor x) l w _ _).trans
      (mul_le_one' (h.leftInv x.x) (h.rightInv x.y))
  right i := by
    let x := layout T L i
    rw [size,← right_hom e x]
    exact ((x.tensor W).map_le x l w _ _).trans
      (mul_le_one' (h.right x.x) (h.left x.y))
  rightInv i := by
    let x := layout T L i
    rw [size,← right_inv e x]
    exact (x.map_le (x.tensor W) l w _ _).trans
      (mul_le_one' (h.rightInv x.x) (h.leftInv x.y))

end Exterior
end CatLib.Frobenius.FusionTree
