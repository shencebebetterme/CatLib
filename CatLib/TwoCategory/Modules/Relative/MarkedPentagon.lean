/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:00:29 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedTensor
public import CatLib.TwoCategory.Modules.Relative.Pentagonator

/-! # The pentagonator on marked families -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option quotPrecheck false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D E : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' M'' : MarkedFamily k I A B} {N N' N'' : MarkedFamily k I B C}
    {P P' : MarkedFamily k I C D} {Q : MarkedFamily k I D E}

local notation "T" M:max N:max => relativeTensor (M).base (N).base

local infixl:71 " ⊠ " => tensor

variable (M N P Q)

/-- The pentagonator carries the prescribed comparison with the completely
right-associated tensor through both paths of the pentagon. -/
def Cell.pentagon :
    Cell ((Arrow.assoc (M ⊠ N) P Q).comp (Arrow.assoc M N (P ⊠ Q)))
      ((((Arrow.assoc M N P).tensor (Arrow.id Q)).comp (Arrow.assoc M (N ⊠ P) Q)).comp
        ((Arrow.id M).tensor (Arrow.assoc N P Q))) where
  iso := M.base.relativePentagonator N.base P.base Q.base
  comm i := by
    change (M.base.relativePentagonator N.base P.base Q.base).hom.hom.hom.app
        ((M.base.fourGenerators N.base P.base Q.base).obj (((M.pt i,N.pt i),P.pt i),Q.pt i)) ≫
      (M.base.pentagonLongPoint N.base P.base Q.base (M.pt i) (N.pt i) (P.pt i) (Q.pt i)).hom =
      (M.base.pentagonShortPoint N.base P.base Q.base (M.pt i) (N.pt i) (P.pt i) (Q.pt i)).hom
    rw [relativePentagonator_pure]
    simp only [pentagonPoint, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
