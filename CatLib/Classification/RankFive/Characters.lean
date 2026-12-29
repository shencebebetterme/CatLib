/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:38:41 +08:00
-/
module

public import CatLib.Classification.RankFive.Commutativity
public import CatLib.FusionCategory.Sphericalization.CommutativeRows
public import CatLib.FusionCategory.Codegree.PositivePivot

/-! # Complete ordinary and signed character tables in rank five -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

namespace RankFive

export IsPseudoUnitary (codegree_object codegree_divides codegree_dNumber)

variable (rank : Fintype.card (SimpleClass C) = 5)

def rowEquiv : SimpleClass C ≃ (GrothendieckRing C →+* ℂ) :=
  let h := Codegree.rows_of_commute (grothendieck_comm rank)
  Equiv.ofBijective h.choose h.choose_spec

def signedRowEquiv : SimpleClass C ≃ (signedGrothendieckRing C →+* ℂ) :=
  Classical.choice (signed_rows_of_cover_commute (cover_comm rank))

include rank

theorem row_card [Fintype (GrothendieckRing C →+* ℂ)] :
    Fintype.card (GrothendieckRing C →+* ℂ) = 5 :=
  (Fintype.card_congr (rowEquiv rank)).symm.trans rank

theorem signed_row_card [Fintype (signedGrothendieckRing C →+* ℂ)] :
    Fintype.card (signedGrothendieckRing C →+* ℂ) = 5 :=
  (Fintype.card_congr (signedRowEquiv rank)).symm.trans rank

end RankFive
end CatLib
