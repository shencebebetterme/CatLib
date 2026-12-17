/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:54:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockMass
public import CatLib.FusionCategory.Frobenius.LocalBlockConjugation

/-! # Local FP dimensions at opposite ends of an arbitrary multifusion block

Section 11, before Proposition 11.1. The two sums are equal term by term
under the duality bijection of the ambient rectangular blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096


open BlockMorita LocalBlock
open scoped CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion LocalBlock.action diagonalPreadditive
  ClosedSimpleClasses.fusionCategory LocalBlock.oppositeSimple
variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))

theorem opposite_local_fpDim [Fintype (SimpleClass (Block u u))]
    [Fintype (SimpleClass (Block v v))] (J : Block u v) [Simple J] :
    (generated (homObj J J)).fpDim =
      (generated (homObj (opposite J) (opposite J))).fpDim := by
  let := LocalBlock.finite u v
  let := LocalBlock.finite v u
  let := SimpleClass.fintype ℂ (Block u v)
  let := SimpleClass.fintype ℂ (Block v u)
  rw [fpDim_block_sum u v _ J (mem_generated _),fpDim_block_sum v u _ (opposite J) (mem_generated _)]
  apply Fintype.sum_equiv (oppositeEquiv u v)
  intro i
  let e := oppositeEquiv_rep u v i
  let E := generated (homObj (opposite J) (opposite J))
  refine if_congr ((generated_opposite_iff J i.rep).trans ?_) ?_ rfl
  · exact ⟨E.property.prop_of_iso (homObj_iso v u (opposite J) e).symm,
      E.property.prop_of_iso (homObj_iso v u (opposite J) e)⟩
  · exact (end_symmetry u v i.rep).trans (fusionFPDim_iso ℂ (end_iso v u e).symm)

end CatLib.Frobenius.Local
