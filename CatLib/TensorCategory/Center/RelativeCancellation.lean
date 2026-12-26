/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:25:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeProductDifference
public import CatLib.TensorCategory.Center.RelativeRigid
public import CatLib.TensorCategory.Center.RelativeDimensionLimits
public import CatLib.CategoryTheory.Monoidal.RelativeCenterSupported
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Invertible objects and supported isomorphisms in a relative center -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

section
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : D ⥤ C} [F.Monoidal]

/-- Relative central structures on two invertible objects admit an exchange
whenever the ambient category is braided. -/
def exchangeInvertible [BraidedCategory C] [F.Full] [F.Faithful] (X Y : RelativeCenter F)
    (x : IsTensorInvertible X.1) (y : IsTensorInvertible Y.1) : X ⊗ Y ≅ Y ⊗ X := by
  let := x.isEquivalence_tensorRight
  let := y.isEquivalence_tensorRight
  exact isoMk (β_ X.1 Y.1) (X.2.exchange Y.2)

variable [RigidCategory C] [RigidCategory D]

theorem invertible {X : RelativeCenter F} (h : IsTensorInvertible X.1) : IsTensorInvertible X := by
  obtain ⟨a,b⟩ := h.pairing_isIso (X.1ᘁ : C)
  have ev : IsIso ((forget F).map (ε_ X (Xᘁ))) := a
  have co : IsIso ((forget F).map (η_ X (Xᘁ))) := b
  exact (isTensorInvertible_iff_pairing_isIso X (Xᘁ)).mpr
    ⟨isIso_of_reflects_iso _ (forget F),isIso_of_reflects_iso _ (forget F)⟩

end

variable {P : ObjectProperty C} [P.IsMonoidal]

/-- A relative central object already supported in the testing category
has a canonical lift to its ordinary center, with the same carrier. -/
def supported (X : RelativeCenter P.ι) (hx : P X.1) : Center P.FullSubcategory :=
  ⟨⟨X.1,hx⟩,{
    β V := P.isoMk (X.2.β V)
    naturality f := P.hom_ext (X.2.naturality f)
    monoidal V W := P.hom_ext (inclusion_hexagon X V W) }⟩

def supportedIso {X Y : RelativeCenter P.ι} (hx : P X.1) (hy : P Y.1)
    (e : X ≅ Y) : supported X hx ≅ supported Y hy where
  hom := ⟨P.homMk e.hom.f,fun V => P.hom_ext (e.hom.comm V)⟩
  inv := ⟨P.homMk e.inv.f,fun V => P.hom_ext (e.inv.comm V)⟩
  hom_inv_id := Center.ext _ _ (P.hom_ext (congrArg Hom.f e.hom_inv_id))
  inv_hom_id := Center.ext _ _ (P.hom_ext (congrArg Hom.f e.inv_hom_id))

end CatLib.RelativeCenter
