/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:43:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedTwist

/-! # The neutral marking under a normalized associator twist

Rescaling the homogeneous associator changes neither the products nor
the two module translations. Comparing the two units identifies the
marked objects and their ordinary and twisted crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    {P : PicardMultiplication k G C} (a : P.CoherentReassociation)
    (b : P.CoherentReassociation)

local notation "A" => a.pieces
local notation "B" => b.pieces
local notation "U" => 𝟙_ (A)
local notation "W" => 𝟙_ (B)
local notation "J" => CoherentReassociation.marking a
local notation "K" => CoherentReassociation.marking b

/-- The associator of the corrected pieces scales by the same cocycle. -/
theorem twist_associator {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z)
    (X Y Z : a.pieces) :
    (α_ (show (a.twist hz).pieces from X) Y Z).hom =
      z X.degree Y.degree Z.degree • (α_ X Y Z).hom := by
  change (TensorReassociation.ofMonoidal (a.twist hz).pieces).α _ _ _ =
    _ • (TensorReassociation.ofMonoidal a.pieces).α X Y Z
  rw [assoc_eq,assoc_eq]
  change (P.comparisons (a.twist hz).val).reassociation.α X Y Z =
    z X.degree Y.degree Z.degree • (P.comparisons a.val).reassociation.α X Y Z
  rw [twist_val,scale_α]
  rfl

theorem unit_degree : (show P.Homogeneous from (U)).degree = 1 :=
  (a.property.1.neutralTensor a.identityCorrection).neutral _

/-- The unit isomorphism of the identity on the underlying tensor bifunctor. -/
def unitChange : (U) ≅ (W) :=
  (ρ_ (show B from U)).symm ≪≫ (λ_ (show A from W))

def UnitsAgree : Prop := ∀ X Y Z : a.pieces, Y.degree = 1 →
    (α_ (show B from X) Y Z).hom = (α_ X Y Z).hom

variable (p : a.UnitsAgree b)
include p in
theorem left_unitChange (X : a.pieces) :
    (a.unitChange b).hom ▷ X ≫ (λ_ (show B from X)).hom = (λ_ X).hom := by
  let Y : A := W
  let Z : B := U
  have h : (λ_ Y).hom ▷ X = (α_ (U) Y X).hom ≫ (λ_ (Y ⊗ X)).hom := by
    rw [leftUnitor_tensor_hom,Iso.hom_inv_id_assoc]
  change ((ρ_ Z).inv ≫ (λ_ Y).hom) ▷ X ≫ _ = _
  erw [comp_whiskerRight,Category.assoc,h,Category.assoc,
    ← leftUnitor_naturality (show Y ⊗ X ⟶ X from (λ_ (show B from X)).hom),
    ← p (U) Y X b.unit_degree]
  erw [triangle_assoc_comp_right_inv_assoc Z (show B from X)]
  exact (whiskerLeftIso Z (λ_ (show B from X))).inv_hom_id_assoc (λ_ X).hom

include p in
theorem right_unitChange (X : a.pieces) :
    (show B from X) ◁ (a.unitChange b).hom ≫ (ρ_ (show B from X)).hom = (ρ_ X).hom := by
  let Y : A := W
  let Z : B := U
  let x : B := X
  change x ◁ ((ρ_ Z).inv ≫ (λ_ Y).hom) ≫ (ρ_ x).hom = _
  erw [whiskerLeft_comp,Category.assoc,← triangle_assoc_comp_right_assoc X Y,
    rightUnitor_naturality (show x ⊗ Z ⟶ x from (ρ_ X).hom)]
  have e : (α_ x Z (W)).inv = (α_ X (U) Y).inv := by
    apply (cancel_epi (α_ x Z (W)).hom).mp
    rw [Iso.hom_inv_id]
    erw [p X (U) Y a.unit_degree,Iso.hom_inv_id]
  erw [← e,← rightUnitor_tensor_inv_assoc x Z,Iso.inv_hom_id_assoc]

/-- Identify the two markings by translating the comparison of the units. -/
def markChange : (J) ≅ (K) :=
  NatIso.ofComponents (fun T => (a.unitMark T).symm ≪≫
      (P.translateLeft T).mapIso (a.unitChange b) ≪≫ b.unitMark T) (by
    intro T S f
    apply (cancel_epi (a.unitMark T).hom).mp
    rw [← Category.assoc,← a.unitMark_natural,Category.assoc]
    change _ ≫ (a.unitMark S).hom ≫ (a.unitMark S).inv ≫
        (P.translateLeft S).map (a.unitChange b).hom ≫ (b.unitMark S).hom =
      (a.unitMark T).hom ≫ ((a.unitMark T).inv ≫ (P.translateLeft T).map (a.unitChange b).hom ≫
        (b.unitMark T).hom) ≫ (K).map f
    erw [Iso.hom_inv_id_assoc,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      P.leftActMap_natural_assoc,b.unitMark_natural])

end CatLib.PicardMultiplication.CoherentReassociation
