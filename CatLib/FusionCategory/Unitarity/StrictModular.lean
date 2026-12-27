/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:59:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.BraidedStrictification
public import CatLib.FusionCategory.Unitarity.StrictTrace
public import CatLib.TensorCategory.Equivalence.Modular

/-! # Strict unitary modular models

The unitary ribbon on the word category is unique. Positivity makes
evaluation preserve its twist, and the original trace is recovered on
all endomorphisms. Modularity then follows by reindexing the S-matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- A faithful linear ribbon functor preserves and reflects the value of
the right trace whenever it is scalar. No simplicity of the unit is needed. -/
theorem RibbonStructure.rightTrace_map_iff {k : Type*} [Field k] {C D : Type*}
    [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RigidCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D)
    (F : C ⥤ D) [F.Linear k] [F.Braided] [F.Faithful]
    (h : TensorCategory.PreservesTwist F r.θ s.θ) {X : C} (f : X ⟶ X) (a : k) :
    r.toBraidingTwist.toPivotal.rightTrace f = a • 𝟙 (𝟙_ C) ↔
      s.toBraidingTwist.toPivotal.rightTrace (F.map f) = a • 𝟙 (𝟙_ D) := by
  rw [← r.isTraceSpherical f, ← s.isTraceSpherical (F.map f)]
  change TensorCategory.ribbonTrace r.θ f = _ ↔ TensorCategory.ribbonTrace s.θ (F.map f) = _
  have e : ε F ≫ F.map (a • 𝟙 (𝟙_ C)) ≫ η F = a • 𝟙 (𝟙_ D) := by
    rw [F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      Functor.Monoidal.ε_η]
  rw [TensorCategory.ribbonTrace_map F h, ← e, cancel_epi, cancel_mono,
    F.map_injective.eq_iff]

namespace Strictification
universe u v

attribute [local instance] evalAdditive evalLinear

/-- A strict unitary modular category with the same object and morphism
universes and a unitary braided evaluation preserving twist and right trace. -/
theorem exists_strict_modular_model (C : Type u) [Category.{v} C]
    [M : UnitaryModularTensorCategory C] :
    ∃ (D : Type u) (_ : Category.{v} D) (N : UnitaryModularTensorCategory D)
      (_ : Bicategory.Strict (MonoidalSingleObj D))
      (E : D ≌ C) (_ : E.functor.Braided) (_ : E.inverse.Braided),
      TensorCategory.IsUnitaryMonoidalEquivalence E.functor ∧
      TensorCategory.PreservesTwist E.functor N.ribbon.θ M.ribbon.θ ∧
      ∀ (X : D) (f : X ⟶ X) (a : ℂ),
        N.ribbon.toBraidingTwist.toPivotal.rightTrace f = a • 𝟙 (𝟙_ D) ↔
          M.ribbon.toBraidingTwist.toPivotal.rightTrace (E.functor.map f) = a • 𝟙 (𝟙_ C) := by
  let W := wordUnitaryFusion C
  let : RigidCategory (Words C) := W.rigid
  let : BraidedFusionCategory ℂ (Words C) :=
    { W.toFusionCategory with braided := wordBraiding }
  obtain ⟨s, hs, _⟩ := Unitary.existsUnique_unitaryRibbon (C := Words C)
  let E := strictMonoidalEquivalence C
  have t : TensorCategory.PreservesTwist E.functor s.θ M.ribbon.θ :=
    hs.positive.map_app M.unitaryRibbon.positive E.functor E.fullyFaithfulFunctor
  have hm : s.IsModular ℂ :=
    (TensorCategory.isModular_iff_of_preservesTwist ℂ E.functor t).mpr M.modular
  let := PremodularCategory.ofRibbon ℂ s
  let := ModularFusionCategory.ofModular ℂ hm
  let U := UnitaryModularTensorCategory.ofExisting (Words C) hs
  exact ⟨Words C, inferInstance, U, wordStrict, E, strictMonoidalEquivalence_braided,
    strictMonoidalEquivalence_inverse_braided, strictMonoidalEquivalence_unitary C,
    t, fun _ f a => s.rightTrace_map_iff M.ribbon E.functor t f a⟩

end Strictification
end CatLib
