/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:54:25 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.LaxDescent
public import CatLib.FusionCategory.Center.IdentityAutTransport

/-! # Pullback of a ribbon structure along a fully faithful braided functor

The twist is lifted componentwise by fullness. Balancing and compatibility
with evaluation can be checked after applying the faithful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]

/-- Lift a balancing along a braided embedding, so `F(θ_X) = θ_(F X)`.
This uses neither rigidity nor the ribbon condition. -/
def BraidingTwist.pullback (r : BraidingTwist D) (F : C ⥤ D)
    [F.Full] [F.Faithful] [F.Braided] : BraidingTwist C where
  θ := NatIso.ofComponents (fun X => F.preimageIso (r.θ.app (F.obj X))) (by
    intro X Y f
    apply F.map_injective
    simpa using r.θ.hom.naturality (F.map f))
  tensor X Y := by
    apply F.map_injective
    apply (cancel_epi (μ F X Y)).mp
    simp only [NatIso.ofComponents_hom_app,Functor.preimageIso_hom,Functor.map_preimage,
      Iso.app_hom,Functor.map_comp,μ_map_doubleBraiding_assoc,← μ_natural]
    exact (r.θ.hom.naturality (μ F X Y)).trans (by rw [r.tensor,Category.assoc]; rfl)

@[simp] theorem BraidingTwist.map_pullback (r : BraidingTwist D) (F : C ⥤ D)
    [F.Full] [F.Faithful] [F.Braided] (X : C) :
    F.map ((r.pullback F).θ.hom.app X) = r.θ.hom.app (F.obj X) := F.map_preimage _

namespace RibbonStructure
variable [RightRigidCategory C] [RightRigidCategory D]
    (r : RibbonStructure D) (F : C ⥤ D) [F.Full] [F.Faithful] [F.Braided]

/-- The underlying balancing of the pulled back ribbon structure. -/
def pullbackTwist : BraidingTwist C := r.toBraidingTwist.pullback F

/-- Ribbon duality descends because the twist slides across the image of
`ev_X` composed with the inverse unit constraint. -/
def pullback : RibbonStructure C where
  toBraidingTwist := r.pullbackTwist F
  ribbon := by
    apply (r.pullbackTwist F).isRibbon_of_evaluation
    intro X
    let Y := (Xᘁ : C)
    let u := (Functor.Monoidal.εIso F).inv
    apply F.map_injective
    apply (cancel_mono u).mp
    apply (cancel_epi (μ F Y X)).mp
    have eq (A : C) : F.map ((r.pullbackTwist F).θ.hom.app A) = r.θ.hom.app (F.obj A) :=
      F.map_preimage _
    simp only [Y,Functor.map_comp,Category.assoc,← μ_natural_right_assoc,← μ_natural_left_assoc,eq]
    exact r.twist_form (μ F Y X ≫ F.map (ε_ X Y) ≫ u)

@[simp] theorem map_pullback (X : C) :
    F.map ((r.pullback F).θ.hom.app X) = r.θ.hom.app (F.obj X) := F.map_preimage _

end RibbonStructure
end CatLib
