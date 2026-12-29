/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Basic
public import CatLib.Models.GradedVec.Twist
public import CatLib.TensorCategory.SimpleGroup

/-! # Tensor and pointed fusion structures on cocycle twists -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.TwistedGradedVec

universe u
variable {k G : Type u} [Field k] [Group G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)

/-- The cocycle associator and the chosen duals of inverse-degree lines. -/
instance pointedTensorStructure : PointedTensorCategory k (TwistedGradedVec ω hω) where
  toTensorCategory := TensorCategory.ofExisting k _
  pointed := pointed ω hω

/-- For finite `G` the cocycle twist is a pointed fusion category with the given associator. -/
instance pointedFusionStructure [Finite G] : PointedFusionCategory k (TwistedGradedVec ω hω) where
  toFusionCategory := FusionCategory.ofExisting k _
  pointed := (pointedTensorStructure ω hω).pointed

open GradedVec
open scoped CatLib.GradedVec.Convolution

/-- The homogeneous lines identify the group of simples for an arbitrary
twisted group category, including those which admit no braiding. -/
theorem line_groupOfSimples {H : Type u} [Group H] [Finite H]
    {ω : H → H → H → kˣ} (hω : IsAssociatorCocycle ω) :
    CatLib.TensorCategory.IsGroupOfSimples (C := TwistedGradedVec ω hω) (G := H) (line k) := by
  refine ⟨simple_line k, ?_, fun g h => ⟨tensorLines _ hω g h⟩,
    (TwistedGradedVec.pointed _ hω), inferInstance⟩
  intro X s
  obtain ⟨g,⟨e⟩⟩ := @line_iso_simple k _ H X s
  exact ⟨g,⟨e.symm⟩, fun a i => (simpleClassEquiv k (G := H)).injective
    (SimpleClass.of_eq_iff.mpr ⟨i.some.symm ≪≫ e.symm⟩)⟩

end CatLib.TwistedGradedVec
