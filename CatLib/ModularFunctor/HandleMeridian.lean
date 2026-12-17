/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:52:58 +08:00
-/
module

public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.ModularFunctor.PuncturedTorus

/-! # The meridian twist on the full handle -/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory CategoryTheory.Limits MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [BraidedCategory C] (r : RibbonStructure C)
local notation "L" => SimpleClass C

/-- The twist on the left strand of each handle channel, as an
automorphism of the handle itself. -/
def handleMeridian : Aut (handleObject (C := C) k) :=
  .of (biproduct.mapIso (f := handleSummand k) (g := handleSummand k) fun j =>
    let i := (Fintype.equivFin L).symm j
    whiskerRightIso (r.θ.app i.rep) (fusionDualClass k i).rep)

/-- No strand crosses between channels. The action on the entire
summand is the scalar of the simple left label. -/
theorem handleMeridian_channel (j : Fin (Fintype.card L)) :
    (handleMeridian k r).asIso.hom ≫ biproduct.π (handleSummand k) j =
      twistScalar k r ((Fintype.equivFin L).symm j) • biproduct.π (handleSummand k) j := by
  change biproduct.map (f := handleSummand k) (g := handleSummand k)
    (fun j => r.θ.hom.app ((Fintype.equivFin L).symm j).rep ▷
      (fusionDualClass k ((Fintype.equivFin L).symm j)).rep) ≫ _ = _
  rw [biproduct.map_π]
  let i := (Fintype.equivFin L).symm j
  have diagonal : (r.θ.hom.app i.rep : i.rep ⟶ i.rep) ▷ (fusionDualClass k i).rep =
      twistScalar k r i • 𝟙 (handleSummand k j) := by
    rw [← twistScalar_smul_id k r i, MonoidalLinear.smul_whiskerRight]
    exact congrArg (twistScalar k r i • ·) (id_whiskerRight _ _)
  exact (congrArg (biproduct.π (handleSummand k) j ≫ ·) diagonal).trans
    (by rw [Linear.comp_smul, Category.comp_id])

/-- All punctures have the same meridian eigenvalue on channel `j`.
The source `U` need not be simple. -/
theorem meridian_on_block {U : C} (f : U ⟶ handleObject (C := C) k)
    (j : Fin (Fintype.card L)) :
    onBlock k U _ (handleMeridian k r) f ≫ biproduct.π (handleSummand k) j =
      twistScalar k r ((Fintype.equivFin L).symm j) • (f ≫ biproduct.π (handleSummand k) j) := by
  change (f ≫ (handleMeridian k r).asIso.hom) ≫ _ = _
  rw [Category.assoc, handleMeridian_channel, Linear.comp_smul]

end CatLib.ModularFunctor
end
