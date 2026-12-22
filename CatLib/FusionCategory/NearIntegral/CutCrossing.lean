/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:16:58 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.CutProjector

/-! # Ordinary crossings on a summand of the exceptional block -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
variable {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
variable (p : PivotalStructure C)
set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

include h in
theorem piece_crossing {B : Center C} (s : B ⟶ U) (r : U ⟶ B)
    {a : I} (ha : a ≠ ρ) :
    piece ρ s r ▷ a.rep ≫ (B.2.β a.rep).hom =
      (B.2.β a.rep).hom ≫ a.rep ◁ piece ρ s r := by
  unfold piece
  rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,r.comm,
    ← Category.assoc (cut ρ ▷ _),h.cut_crossing ha,Category.assoc,← Category.assoc,s.comm,
    Category.assoc,whiskerLeft_comp,whiskerLeft_comp]

include h in
def pieceCrossing {B : Center C} (s : B ⟶ U) (r : U ⟶ B)
    {Y : C} (u : Y ⟶ B.1) (v : B.1 ⟶ Y)
    (uv : u ≫ v = 𝟙 Y) (vu : v ≫ u = piece ρ s r)
    {a : I} (ha : a ≠ ρ) :
    Y ⊗ a.rep ≅ a.rep ⊗ Y where
  hom := u ▷ _ ≫ (B.2.β a.rep).hom ≫ _ ◁ v
  inv := _ ◁ u ≫ (B.2.β a.rep).inv ≫ v ▷ _
  hom_inv_id := by
    simp only [Category.assoc,← whiskerLeft_comp_assoc,vu]
    rw [← Category.assoc (B.2.β a.rep).hom,← h.piece_crossing s r ha,
      Category.assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight,← comp_whiskerRight,
      ← vu,Category.assoc v u,uv,Category.comp_id,uv,id_whiskerRight]
  inv_hom_id := by
    simp only [Category.assoc,← comp_whiskerRight_assoc,vu]
    rw [← Category.assoc (piece ρ s r ▷ a.rep),h.piece_crossing s r ha,
      Category.assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp,← whiskerLeft_comp,
      ← vu,Category.assoc v u,uv,Category.comp_id,uv,whiskerLeft_id]

end CatLib.IsNearIntegralAt
