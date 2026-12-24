/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:08:39 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SphericalQuotient

/-! # The tensor unit under projection by a pivotal trace

The identity is a separating test for maps of the unit. In particular,
semisimplification preserves and reflects the scalar-unit condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (p : PivotalStructure C)
local notation "T" => p.cyclicTrace k

/-- All endomorphisms of the tensor unit are preserved faithfully. -/
theorem project_unit_bijective : Function.Bijective ((T).project.mapEnd (𝟙_ C)) := by
  constructor
  · intro a b h
    have eq : (T).relation a.asHom b.asHom :=
      (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp (congrArg End.asHom h)
    have e := eq (𝟙 _)
    rw [Category.comp_id, Category.comp_id] at e
    change p.leftTrace a.asHom = p.leftTrace b.asHom at e
    exact End.ext (by rwa [leftTrace_on_unit, leftTrace_on_unit] at e)
  · intro a
    obtain ⟨f,h⟩ := (T).project.map_surjective a.asHom
    exact ⟨End.of f, End.ext h⟩

/-- The projected unit has scalar endomorphisms exactly when the original unit does. -/
theorem project_unit_scalars_iff :
    Function.Bijective (algebraMap k (End ((T).project.obj (𝟙_ C)))) ↔
    Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  have eq : ⇑(algebraMap k (End ((T).project.obj (𝟙_ C)))) =
      ((T).project.mapEnd (𝟙_ C)) ∘ (algebraMap k (End (𝟙_ C))) := by
    funext a
    apply End.ext
    change a • 𝟙 ((T).project.obj (𝟙_ C)) = (T).project.map (a • 𝟙 (𝟙_ C))
    rw [(T).project.map_smul, (T).project.map_id]
  rw [eq]
  exact (p.project_unit_bijective k).of_comp_iff' _

end CatLib.PivotalStructure
