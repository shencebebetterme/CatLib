/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.TensorCategory.Pivotal.Trace

/-! # The pivotal structure of a twist and its ribbon criterion -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace CatLib
open FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- Composing the twist with Drinfeld's comparison gives the associated pivot. -/
def BraidingTwist.toPivotal (t : BraidingTwist C) : PivotalStructure C where
  iso := t.θ ≪≫ drinfeldNatIso C
  tensor X Y := by
    let a (Z : C) : Z ⟶ Z := t.θ.hom.app Z
    have hc : (doubleBraiding X Y).hom ≫ (a X ⊗ₘ a Y) =
        (a X ⊗ₘ a Y) ≫ (doubleBraiding X Y).hom := by
      simp [doubleBraiding, braiding_naturality]
    change t.θ.hom.app (X ⊗ Y) ≫ (drinfeldIso (X ⊗ Y)).hom =
      ((a X ≫ (drinfeldIso X).hom) ⊗ₘ (a Y ≫ (drinfeldIso Y).hom)) ≫ _
    rw [t.tensor, hc, Category.assoc, drinfeldIso_tensor, ← Category.assoc, tensorHom_comp_tensorHom]

/-- Closing the identity with the twist computes its pivotal dimension (EGNO 8.10.14). -/
theorem RibbonStructure.pivotalDimension_eq_closure (r : RibbonStructure C) (X : C) :
    (r.toBraidingTwist.toPivotal.dim X).asHom =
      η_ X (Xᘁ) ≫ r.θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ) := by
  simpa [RibbonStructure.trace, BraidingTwist.toPivotal, PivotalStructure.dim, drinfeldNatIso]
    using r.trace_eq_closure (𝟙 X)

/-- The left trace of the Drinfeld–twist pivot is the ribbon trace. -/
theorem RibbonStructure.leftTrace_eq_trace (r : RibbonStructure C) {X : C} (f : X ⟶ X) :
    r.toBraidingTwist.toPivotal.leftTrace f = (r.trace f).asHom := rfl

/-- The pivot induced by a ribbon twist is spherical on arbitrary endomorphisms. -/
theorem RibbonStructure.isTraceSpherical (r : RibbonStructure C) :
    r.toBraidingTwist.toPivotal.IsTraceSpherical := by
  intro X f
  rw [PivotalStructure.rightTrace_eq_leftTrace_mate, r.leftTrace_eq_trace, r.leftTrace_eq_trace,
    r.trace_mate]

/-- The dimensions of an object and its dual agree for the pivot induced by a ribbon twist. -/
theorem RibbonStructure.isSpherical (r : RibbonStructure C) : r.toBraidingTwist.toPivotal.IsSpherical :=
  r.isTraceSpherical.isSpherical

/-- EGNO 8.10.12. A twist on a braided fusion category gives a spherical
pivotal structure precisely when its components respect duality. -/
theorem BraidingTwist.isSpherical_iff_isRibbon (k : Type*) [Field k] [IsAlgClosed k] [Abelian C]
    [Linear k C] [MonoidalPreadditive C] [IsFusionCategory k C] (t : BraidingTwist C) :
    t.toPivotal.IsSpherical ↔ t.IsRibbon :=
  ⟨fun h => twist_dual_of_spherical k t.toPivotal h t.θ (fun _ => rfl),
   fun h => (RibbonStructure.mk t h).isSpherical⟩

end CatLib
