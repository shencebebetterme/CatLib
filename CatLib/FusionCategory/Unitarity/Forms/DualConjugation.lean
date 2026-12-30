/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:26:41 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Forms.Resolution
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.CategoryTheory.DualityFunctor.Properties

/-! # Forms from a conjugate-linear tensor functor realizing duality

In a braided rigid category the right-duality equivalence from the
opposite category can be made strong monoidal. Composing its inverse
with a conjugate-linear functor inducing duality on simple classes
gives a contravariant tensor functor fixing those classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor
open CategoryTheory MonoidalCategory Opposite
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

/-- The choice of a form on each simple representative comes only
from the action on simple classes. -/
theorem of_dual_conjugation (E : C ⥤ C) [E.Monoidal] [E.Additive]
    (smul : ∀ {X Y : C} (z : ℂ) (f : X ⟶ Y), E.map (z • f) = conj z • E.map f)
    (dual : ∀ i : SimpleClass C, Nonempty (E.obj i.rep ≅ (i.repᘁ : C))) :
    ∃ D : ContravariantTensor C, Nonempty D.SimpleForms := by
  let T := rightDualOpFunctor C ⋙ unmopFunctor C
  let G := T.asEquivalence
  let : G.functor.Monoidal := by change T.Monoidal; infer_instance
  let : G.functor.Additive := by change T.Additive; infer_instance
  let : Linear ℂ Cᵒᵖ := Linear.opLinear ℂ C
  let : G.functor.Linear ℂ := rightDualOpFunctor_comp_unmopFunctor_linear ℂ
  let := G.inverseMonoidal
  let := G.inverse_additive
  let := G.inverseLinear ℂ
  let D : ContravariantTensor C := {
    F := E ⋙ G.inverse
    map_smul := by
      intro X Y z f
      rw [Functor.comp_map,Functor.comp_map,smul,Functor.map_smul]
      rfl }
  refine ⟨D,⟨fun i => ?_⟩⟩
  let a : E.obj i.rep ≅ G.functor.obj (op i.rep) := Classical.choice (dual i)
  exact (G.unitIso.app (op i.rep) ≪≫ G.inverse.mapIso a.symm).unop.symm

end CatLib.ContravariantTensor
