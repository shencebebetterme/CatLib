/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:08:39 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SphericalQuotient
public import CatLib.TensorCategory.AdditiveSpherical
import CatLib.CategoryTheory.Linear.KaroubianQuotient
import CatLib.TensorCategory.Pivotal.Linearity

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

namespace CategoryTheory.IsAdditiveSpherical
open CatLib MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
    [RigidCategory C] [p : PivotalStructure C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [h : IsAdditiveSpherical k C]

/-- Barrett–Westbury, Theorem 2.9 (quantum-topology R258). The quotient by
the trace radical still has scalar unit and finite-dimensional morphism spaces.
Its trace pairing separates morphisms in either argument. -/
theorem negligible_quotient :
    letI := p.trace_tensorStable k h.out
    letI := TensorStable.projectPivot (p.cyclicTrace k).relation p
    IsAdditiveSpherical k (p.cyclicTrace k).Quot ∧ IsNonDegenerate (p.cyclicTrace k).Quot := by
  let := p.trace_tensorStable k h.out
  let q := TensorStable.projectPivot (p.cyclicTrace k).relation p
  have hs : q.IsTraceSpherical := TensorStable.projectPivot_spherical _ p h.out
  have fin := h.finite_hom
  have : Fact q.IsTraceSpherical := ⟨hs⟩
  refine ⟨⟨(p.project_unit_scalars_iff k).mpr h.algebraMap_bijective,
    (p.cyclicTrace k).quotient_hom_finite⟩, ?_⟩
  have sep {X Y : (p.cyclicTrace k).Quot} (f : X ⟶ Y)
      (hf : ∀ g : Y ⟶ X, q.rightTrace (f ≫ g) = 0) : f = 0 :=
    p.sphericalQuotient_nondegenerate k h.out f fun g => (hs _).trans (hf g)
  exact fun _ _ => ⟨sep, fun g hg => sep g fun f =>
    (ChosenPivotal.rightTrace_comp_comm g f).trans (hg f)⟩

end CategoryTheory.IsAdditiveSpherical
