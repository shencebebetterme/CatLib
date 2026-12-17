/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:00:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrontStrand

/-! # Evaluation at the first two strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

open scoped MonoidalCategory

omit [BraidedCategory C] in
theorem front_bend {L : C} (a : ExactPairing L X) (v : L ⊗ X ⟶ 𝟙_ C)
    (f : D ⟶ L ⊗ (X ⊗ Y)) :
    front a.coevaluation' v (X ◁ f ≫ consume a.evaluation' (X ⊗ Y)) =
      f ≫ consume v Y := by
  let l := @tensorLeftHomEquiv C _ _ D L X (X ⊗ Y) a
  calc
    _ = l (l.symm f) ≫ consume v Y := by
      dsimp only [front,l,tensorLeftHomEquiv,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,consume]
      monoidal
    _ = _ := by rw [l.apply_symm_apply]

local notation "p" => r.toBraidingTwist.toPivotal
local notation "R" => (Xᘁ : C)

theorem front_cap (f : D ⟶ ((R ⊗ X) ⊗ Y) ⊗ Z) :
    front (rotationCup p X) (ε_ X (Xᘁ))
      (bend (pivotalCap p X) (f ≫ (α_ R X Y).hom ▷ Z) ≫ (α_ X Y Z).hom) =
      (f ≫ (ε_ X (Xᘁ)) ▷ Y ▷ Z) ≫ (λ_ Y).hom ▷ Z := by
  let a : ExactPairing R X := @exactPairingCongrRight C _ _ R X (Rᘁ : C)
    (RightRigidCategory.rightDual R).exact ((p).iso.app X)
  let g := ((f ≫ (α_ R X Y).hom ▷ Z) ≫ (α_ R (X ⊗ Y) Z).hom) ≫ R ◁ (α_ X Y Z).hom
  rw [bend,Category.assoc,← consume_natural,← Category.assoc,← whiskerLeft_comp]
  change front a.coevaluation' (ε_ X (Xᘁ)) (X ◁ g ≫ consume a.evaluation' _) = _
  rw [front_bend]
  dsimp only [g,consume]
  monoidal

namespace Operator

def incomingDual (X : C) : Operator r (Xᘁ : C) := negative (pivotalCap p X) r

theorem cap_good (X : C) :
    Good ((incomingDual r X).pair (positive r X)) (unit r) (ε_ X (Xᘁ)) := by
  intro Y P U V f hf
  let g := bend (pivotalCap p X) (f ≫ (α_ (Xᘁ : C) X Y).hom ▷ V.obj)
  have h := pair_out (incomingDual r X) (positive r X) P hf
  change P.holds ((Word.atom X).pair U) ((Word.atom X).pair V)
    (g ≫ slide X Y V.obj) at h
  have hg : P.holds ((Word.atom X).pair U) ((Word.atom X).pair V)
      ((g ≫ (α_ X Y V.obj).hom) ≫ pass X Y V.obj) := by
    rwa [pass,Category.assoc,Iso.hom_inv_id_assoc]
  have hs := P.first (.atom X) (g ≫ (α_ X Y V.obj).hom) hg
  dsimp only [g,Word.obj] at hs
  rw [front_cap] at hs
  exact hs

end Operator

end CatLib.Frobenius.Alexander
