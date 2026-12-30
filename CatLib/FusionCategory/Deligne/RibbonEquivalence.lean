/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:33:09 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.ModelRibbon
public import CatLib.FusionCategory.Deligne.ModelEquivalence
public import CatLib.FusionCategory.Deligne.BraidedFactorization
public import CatLib.FusionCategory.MugerRibbonSplitting

/-! # Ribbon equivalences for Deligne products

Componentwise ribbon equivalences induce ribbon equivalences of matrix
products. For centralizing exact factors, multiplication identifies the
ambient ribbon with the product of its restrictions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct FusionCenter
open scoped CategoryTheory.Prod
universe u
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding

namespace DeligneTensorProduct

variable (k : Type u) [Field k] [IsAlgClosed k]
    {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [FusionCategory k A] [FusionCategory k B] [BraidedCategory A] [BraidedCategory B]
    (r : RibbonStructure A) (s : RibbonStructure B)

/-- Identify the twist on the universal exterior pair using its singleton model. -/
theorem productRibbon_exterior (X : A) (Y : B) :
    (productRibbon k r s).θ.hom.app ((ofFusion k A B).tensor.obj.obj (X,Y)) =
      (ofFusion k A B).tensor.obj.map (r.θ.hom.app X ×ₘ s.θ.hom.app Y) := by
  let i := ofFusionExteriorIso k A B
  apply (cancel_mono (i.hom.app (X,Y))).mp
  exact ((productRibbon k r s).θ.hom.naturality (i.hom.app (X,Y))).symm.trans
    ((congrArg (i.hom.app (X,Y) ≫ ·) (productRibbon_pair k r s X Y)).trans
      (i.hom.naturality (r.θ.hom.app X ×ₘ s.θ.hom.app Y)).symm)

theorem productRibbon_hom :
    (productRibbon k r s).θ.hom = (ofFusion k A B).productEnd r.θ.hom s.θ.hom :=
  ((ofFusion k A B).eq_productEnd_iff _ _ _).mpr (productRibbon_exterior k r s)

end DeligneTensorProduct

namespace ClosedSimpleClasses.ExactFactorization
attribute [local instance] fusionCategory subBraided
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

/-- The multiplication equivalence is ribbon for the two restricted twists. -/
theorem ribbonEquivalence (h : S.ExactFactorization T) (central : S ≤ T.centralizer)
    (r : RibbonStructure C) :
    RibbonStructure.EquivalentOver k
      (productRibbon k (r.pullback S.property.ι) (r.pullback T.property.ι)) r := by
  let E := h.braidedEquivalence central
  let P := ofFusion k S.Category T.Category
  let H := multiplication S T
  let i : P.tensor.obj ⋙ E.equiv.functor ≅ H.obj := P.liftIso H
  refine ⟨E,fun X => ?_⟩
  rw [productRibbon_hom]
  refine P.map_productEnd _ _ E.equiv.functor
    ⟨inferInstanceAs (PreservesFiniteColimits E.equiv.functor), E.linear⟩ r.θ.hom i
    (fun U V => ?_) X
  have c := (S.property_le_iff _).mpr central
  rw [centralizer,centralizerClasses_property] at c
  exact S.pair_twist r T U V (c U.obj U.property V.obj V.property)

end ClosedSimpleClasses.ExactFactorization
end CatLib
