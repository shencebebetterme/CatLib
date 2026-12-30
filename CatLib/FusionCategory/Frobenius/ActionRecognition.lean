/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:20:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjunctionGraph
public import CatLib.FusionCategory.Frobenius.ActionExtension

/-! # Recognizing module categories by the graph of a generator

A graph isomorphism fixes an intertwiner of the generator's action
that respects duality. Naturality on powers extends it to all objects.
The resulting module equivalence realizes the prescribed vertex map.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction ActionLink
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {X : C} [Simple X] [ExactPairing X X] {t : ℂ}
    (small : fusionFPDim ℂ X < 2) (loop : η_ X X ≫ ε_ X X = t • 𝟙 (𝟙_ C))
    (step : ∀ n, Semisimple.OneNew ℂ (level X (n+2)) (level X n))
    (apart : ∀ n, ∀ f : level X n ⟶ level X (n+1), f = 0)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (level X n)))

include small loop step apart cover

/-- Every matching of action matrices lifts with the prescribed effect
on simple classes. The two actions can be decomposable or zero. -/
theorem module_equivalence_of_action_graph {M N : Type*}
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [Category* N] [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
    (ss : ∀ x : M, IsFiniteSemisimple x) (tt : ∀ y : N, IsFiniteSemisimple y)
    (e : SimpleClass M ≃ SimpleClass N)
    (adj : ∀ s u, moduleActionMatrix ℂ X (e u) (e s) = moduleActionMatrix ℂ X u s) :
    ∃ U : ModuleEquivalence C M N, ∀ i : SimpleClass M, Nonempty (U.toFunctor.obj i.rep ≅ (e i).rep) := by
  obtain ⟨E,lin,rep,T,h⟩ := equivalence_of_action_graph small loop ss tt e adj
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨L⟩ := Dual.leftLinear (P:=ActionLink.ofIso T) h step apart cover
  exact ⟨{ toFunctor := E.functor, linear := L },rep⟩

end CatLib
