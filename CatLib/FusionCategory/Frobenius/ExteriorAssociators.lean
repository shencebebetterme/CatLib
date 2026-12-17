/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:42:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorLattice
public import CatLib.FusionCategory.Frobenius.SumAssociators

/-! # Associators in the coordinates of the two factors -/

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

namespace Box
variable (x : Box T L A) (y : Box T L B) (z : Box T L D)

def pair : C × Cᴹᵒᵖ := (x.x.obj L,mop (x.y.obj L))

theorem assoc_eq :
    (J).map (α_ x.pair y.pair z.pair).hom ≫ (x.tensor (y.tensor z)).iso.hom =
      ((x.tensor y).tensor z).iso.hom ≫ (α_ A B D).hom := by
  simp only [pair,tensor,Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,map_associator,
    Category.assoc]
  erw [μ_δ_assoc,← whiskerLeft_comp_tensorHom,whiskerLeft_μ_δ_assoc,← MonoidalCategory.associator_naturality,
    ← whiskerRight_comp_tensorHom_assoc]
  rfl

theorem assoc_hom :
    ((x.tensor y).tensor z).map (x.tensor (y.tensor z))
      (α_ (x.x.obj L) (y.x.obj L) (z.x.obj L)).hom
      (α_ (z.y.obj L) (y.y.obj L) (x.y.obj L)).inv = (α_ A B D).hom := by
  change ((x.tensor y).tensor z).iso.inv ≫ (J).map (α_ x.pair y.pair z.pair).hom ≫ _ = _
  rw [assoc_eq,Iso.inv_hom_id_assoc]

theorem assoc_inv :
    (x.tensor (y.tensor z)).map ((x.tensor y).tensor z)
      (α_ (x.x.obj L) (y.x.obj L) (z.x.obj L)).inv
      (α_ (z.y.obj L) (y.y.obj L) (x.y.obj L)).hom = (α_ A B D).inv := by
  change (x.tensor (y.tensor z)).iso.inv ≫ (J).map (α_ x.pair y.pair z.pair).inv ≫ _ = _
  rw [Iso.inv_comp_eq]
  apply (cancel_mono (α_ A B D).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,← assoc_eq,← Functor.map_comp_assoc,
    Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]

end Box

namespace Exterior
variable (T) {d : FusionTree I × FusionTree I → ℕ} {l : Lattice k L d}
    {w : AbsoluteValue k ℝ≥0} (h : SumFrame.Associators L l w)

include h in
theorem associators : SumFrame.Associators (line T L) (lattice T l) w where
  hom i j t := by
    let x := layout T L i
    let y := layout T L j
    let z := layout T L t
    rw [size,← x.assoc_hom y z]
    exact (((x.tensor y).tensor z).map_le (x.tensor (y.tensor z)) l w _ _).trans
      (mul_le_one' (h.hom x.x y.x z.x) (h.inv z.y y.y x.y))
  inv i j t := by
    let x := layout T L i
    let y := layout T L j
    let z := layout T L t
    rw [size,← x.assoc_inv y z]
    exact ((x.tensor (y.tensor z)).map_le ((x.tensor y).tensor z) l w _ _).trans
      (mul_le_one' (h.inv x.x y.x z.x) (h.hom z.y y.y x.y))

end Exterior
end CatLib.Frobenius.FusionTree
