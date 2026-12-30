/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:59 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.PseudoUnitary
public import CatLib.FusionCategory.Unitarity.Strictification
public import CatLib.FusionCategory.Unitarity.TracePairing

/-! # Strict C*-models with positive pivotal trace

This treats the categorical part of the strict model problem, independently
of a construction of the unitary fusion category. The right trace is computed
in the original category, so no new pivotal structure on words is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

universe v u
variable {C : Type u} [Category.{v} C] [UnitaryFusionCategory C]

namespace PivotalStructure

/-- A strict model in the original universes, with unitary evaluation and
a positive Hermitian pairing computed using the given pivotal structure. -/
def HasStrictModel (p : PivotalStructure C) : Prop :=
  ∃ (D : Type u) (_ : Category.{v} D) (_ : UnitaryFusionCategory D)
    (_ : Bicategory.Strict (MonoidalSingleObj D))
    (E : C ≌ D) (_ : E.functor.Monoidal) (_ : E.inverse.Monoidal),
    E.functor.Additive ∧ E.functor.Linear ℂ ∧
    TensorCategory.IsUnitaryMonoidalEquivalence E.inverse ∧ p.PositivePairing E.inverse

/-- Positivity identifies the scalar right trace independently of any adjoints. -/
theorem rightTrace_id_of_positive {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
    (i : SimpleClass C) :
    p.rightTrace (𝟙 i.rep) = (fusionFPDim ℂ i.rep : ℂ) • 𝟙 (𝟙_ C) := by
  rw [rightTrace_id, ← hs, ← hp]
  exact congrArg End.asHom ((TensorCategory.unitEndEquiv C ℂ).apply_symm_apply (p.dim i.rep)).symm

end PivotalStructure

/-- Every C*-structure on the underlying linear category gives positive
Hermitian forms for the positive ribbon. Tensor compatibility is not needed. -/
theorem FusionCenter.PositiveRibbon.positivePairing {C : Type u} [Category.{v} C]
    [BraidedFusionCategory ℂ C] [CStarCategory C] {r : RibbonStructure C}
    (h : PositiveRibbon r) : r.toBraidingTwist.toPivotal.PositivePairing (𝟭 C) :=
  r.toBraidingTwist.toPivotal.positivePairing_of_simple (fun i =>
    ⟨_, fusionFPDim_rep_pos ℂ i,
      r.toBraidingTwist.toPivotal.rightTrace_id_of_positive r.isTraceSpherical.isSpherical h i⟩)
    (𝟭 C) (fun _ => rfl)

namespace Strictification

attribute [local instance] evalAdditive evalLinear

/-- A strict unitary model with the original right trace on every morphism
space, for any fixed pivot with positive right dimensions. -/
theorem exists_strict_model (p : PivotalStructure C)
    (hp : ∀ i : SimpleClass C, ∃ r : ℝ, 0 < r ∧ p.rightTrace (𝟙 i.rep) = (r : ℂ) • 𝟙 (𝟙_ C)) :
    p.HasStrictModel := by
  let := wordUnitaryFusion C
  refine ⟨Words C, inferInstance, this, wordStrict, (strictMonoidalEquivalence C).symm,
    strictMonoidalEquivalence_inverse, strictMonoidalEquivalence_functor, ?_, ?_,
    strictMonoidalEquivalence_unitary C, ?_⟩
  · exact inferInstanceAs (strictMonoidalEquivalence C).inverse.Additive
  · exact inferInstanceAs ((strictMonoidalEquivalence C).inverse.Linear ℂ)
  · exact p.positivePairing_of_simple hp (strictMonoidalEquivalence C).functor (fun _ => rfl)

/-- Every unitary fusion category has a strict model with a positive definite
Hermitian trace pairing for the canonical positive spherical pivot. -/
theorem exists_strict_spherical_model (C : Type u) [Category.{v} C] [UnitaryFusionCategory C] :
    ∃ p : PivotalStructure C, p.IsSpherical ∧
      (∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) ∧
      p.HasStrictModel := by
  obtain ⟨p,⟨hs,hp⟩,_⟩ := (Unitary.pseudoUnitary C).existsUnique_positivePivot
  exact ⟨p, hs, hp, exists_strict_model p fun i =>
    ⟨_, fusionFPDim_rep_pos ℂ i, p.rightTrace_id_of_positive hs hp i⟩⟩

end Strictification
end CatLib
