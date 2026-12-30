/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:05:12 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Stabilizer
public import CatLib.TensorCategory.Deequivariantization.PointedDescent

/-! # Central representation embedding of a cyclic group of order three

No braiding on the ambient category is used. The full embedding into
the center remains fully faithful after forgetting the half-braiding,
and its underlying image contains exactly the pointed subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
open ClosedSimpleClasses FiniteGroupRepresentations
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option maxRecDepth 4000
include h

theorem central_representation :
    ∃ (J : FDRep ℂ Three ⥤ Center C) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear ℂ)
      (_ : (J ⋙ Center.forget C).Full) (_ : (J ⋙ Center.forget C).Faithful),
      (J ⋙ Center.forget C).essImage = pointedSubcategory := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  exact Deequivariantization.pointed_representation Three prime (central_pointed_tannakian h)
    (by rw [natCard_three,central_pointed_mass h]; norm_num) (pointed_forget_full h)
    (pointed_forget_image h)

end CatLib.RankFour.RepA4
