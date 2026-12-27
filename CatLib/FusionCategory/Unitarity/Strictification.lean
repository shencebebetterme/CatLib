/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:52:30 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.FullyFaithful
public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import CatLib.FusionCategory.Equivalence
public import CatLib.TensorCategory.Unitary.Coherence
public import CatLib.TensorCategory.UnitaryEquivalence

/-! # Unitary strictification by words

The structural isomorphisms of evaluation are composites of unitary
associators and unitors. Pulling the dagger back along evaluation therefore
makes the induced tensor product compatible with adjoints.
-/

@[expose] public section
noncomputable section
namespace CatLib.Strictification
open CategoryTheory MonoidalCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe v u

section Dagger
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

instance wordDagger : DaggerCategory (Words C) :=
  DaggerCategory.ofFullyFaithful (fullyFaithfulInducedFunctor _)

private theorem eq_unitary {X Y : Words C} (e : X = Y) : IsUnitaryIso (eqToIso e) := by
  subst e
  exact DaggerCategory.dagger_id _

variable [UnitaryMonoidalCategory C]

theorem appendIso_unitary (x y : List C) : IsUnitaryIso (appendIso x y) := by
  unfold IsUnitaryIso
  induction x with
  | nil => exact dagger_leftUnitor _
  | cons a x ih =>
    simp only [appendIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, DaggerCategory.dagger_comp, dagger_associator, dagger_whiskerLeft, ih]

instance wordUnitaryMonoidal : UnitaryMonoidalCategory (Words C) where
  tensor_dagger {X Y X' Y'} f g := by
    apply (evaluation C).map_injective
    change dagger ((appendIso X Y).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (appendIso X' Y').hom) =
      (appendIso X' Y').inv ≫ (dagger f.hom ⊗ₘ dagger g.hom) ≫ (appendIso X Y).hom
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, tensor_dagger,
      show dagger (appendIso X Y).inv = _ from (appendIso_unitary X Y).symm,
      show dagger (appendIso X' Y').hom = _ from appendIso_unitary X' Y',
      Category.assoc]
    rfl
  associator_unitary X Y Z := eq_unitary (List.append_assoc X Y Z)
  leftUnitor_unitary X := eq_unitary (List.nil_append X)
  rightUnitor_unitary X := eq_unitary (List.append_nil X)

theorem evaluation_unitary (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [UnitaryMonoidalCategory C] :
    Unitary.IsUnitary (evaluation C) :=
  ⟨fun _ => rfl, DaggerCategory.dagger_id _, appendIso_unitary⟩

end Dagger

variable (C : Type u) [Category.{v} C] [UnitaryFusionCategory C]

local instance evalAdditive : (strictMonoidalEquivalence C).functor.Additive :=
  inferInstanceAs (evaluation C).Additive

local instance evalLinear : (strictMonoidalEquivalence C).functor.Linear ℂ :=
  inferInstanceAs ((evaluation C).Linear ℂ)

/-- The word model keeps both universes of the original unitary category. -/
@[instance_reducible] def wordUnitaryFusion : UnitaryFusionCategory (Words C) := by
  let := FusionCategory.ofMonoidalEquivalence ℂ (strictMonoidalEquivalence C)
  exact { toFusionCategory := this
          cstar := CStarCategory.ofFullyFaithful (fullyFaithfulInducedFunctor _)
          unitaryMonoidal := wordUnitaryMonoidal }

/-- Evaluation preserves adjoints and has unitary witnesses of essential surjectivity. -/
theorem strictMonoidalEquivalence_unitary :
    TensorCategory.IsUnitaryMonoidalEquivalence (strictMonoidalEquivalence C).functor :=
  ⟨inferInstance, inferInstance, inferInstance, evaluation_unitary C,
    fun Y => ⟨[Y], ρ_ Y, rightUnitor_unitary Y⟩⟩

end CatLib.Strictification
