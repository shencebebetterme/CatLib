/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:33:54 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.ExactSequence
public import CatLib.TensorCategory.Equivariantization.RepTransparency
public import CatLib.TensorCategory.Equivariantization.Subgroup
public import CatLib.Models.FiniteGroupRepresentations.Restriction

/-! # Restriction on the kernel of equivariantization

The canonical inclusion of representations is fully faithful, and braided
for a braided action. It intertwines restriction of equivariance with
restriction of representations by the identity on each copower of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction Limits MonoidalCategory Functor.LaxMonoidal
open scoped SubgroupAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

universe u
variable (k : Type u) [Field k] {G : Type u} [Group G]
    (H : Subgroup G) (C : Type*) [Category* C] [TensorCategory k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]

variable (G) in
/-- The hom space identification on the representation kernel. -/
def repFullyFaithful : (repInclusion k G C).FullyFaithful :=
  (RegularRep.frame k G C).underlyingFullyFaithful
    (IsTensorCategory.unit_scalars (k := k) (C := C))

variable (G) in
instance [BraidedCategory C] [IsBraidedGroupAction G C] : (repInclusion k G C).Braided :=
  (RegularRep.frame k G C).underlyingBraided

variable (G) in
/-- The representation kernel is contained in the Müger center. -/
theorem rep_transparent [BraidedCategory C] [IsBraidedGroupAction G C] (V : FDRep k G)
    (X : EquivariantObject G C) : Centralizes X ((repInclusion k G C).obj V) :=
  (RegularRep.frame k G C).transparent V X

local notation "R" => FiniteGroupRepresentations.restrict k H
local instance : (R).Monoidal := FiniteGroupRepresentations.restrictMonoidal k H

/-- Restriction commutes with the inclusion of representations. -/
def repRestriction :
    repInclusion k G C ⋙ restrict H C ≅ (R) ⋙ repInclusion k H C :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro V W f
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl)

instance repRestriction_monoidal : (repRestriction k H C).hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ (restrict H C).map (ε (repInclusion k G C))) ≫ 𝟙 _ =
      ε (repInclusion k H C) ≫ (repInclusion k H C).map (𝟙 _)
    rw [(repInclusion k H C).map_id, Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  tensor V W := by
    change (𝟙 _ ≫ (restrict H C).map (μ (repInclusion k G C) V W)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (repInclusion k H C) ((R).obj V) ((R).obj W) ≫
        (repInclusion k H C).map (𝟙 _)
    rw [(repInclusion k H C).map_id, id_tensorHom_id, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id]
    rfl

end CatLib.EquivariantObject
