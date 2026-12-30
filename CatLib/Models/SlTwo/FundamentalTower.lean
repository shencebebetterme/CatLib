/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:21:58 +08:00
-/
module

public import CatLib.Models.SlTwo.ModuleGraphs
public import CatLib.FusionCategory.Frobenius.ActionRecognition

/-! # The fundamental tower and recognition of SU(2) actions

The fusion graph of the line of weight one is the path along the
alcove. Its powers alternate parity and acquire at most one new
simple every two steps, with multiplicity one.
-/

@[expose] public section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory ActionLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace RecouplingData
variable {k : ℕ} (D : RecouplingData k) (hk : 1 ≤ k)
local notation "X" => D.spinHalf hk

theorem spinHalf_support (n : ℕ) (i : Weight k) :
    (0 < Module.finrank ℂ ((D.labels i).rep ⟶ level X n) ↔ i.val ≤ n ∧ i.val % 2 = n % 2) ∧
    (i.val = n → Module.finrank ℂ ((D.labels i).rep ⟶ level X n) = 1) := by
  exact (D.pieri hk).support n i

theorem spinHalf_oneNew (n : ℕ) : Semisimple.OneNew ℂ (level X (n+2)) (level X n) :=
  (D.pieri hk).oneNew n

theorem spinHalf_apart (n : ℕ) (f : level X n ⟶ level X (n+1)) : f = 0 :=
  (D.pieri hk).apart n f

theorem spinHalf_cover (i : SimpleClass D.Category) :
    ∃ n, Nonempty (Retract i.rep (level X n)) :=
  (D.pieri hk).cover i

/-- Every vertex matching of two spin-half action graphs lifts to
a module equivalence, for any positive level. -/
theorem spinHalf_recognition {M N : Type*}
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [Category* N] [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction D.Category M] [MonoidalLeftAction D.Category N]
    [LinearModuleCategory D.Category M ℂ] [LinearModuleCategory D.Category N ℂ]
    (ss : ∀ x : M, IsFiniteSemisimple x) (tt : ∀ y : N, IsFiniteSemisimple y)
    (e : SimpleClass M ≃ SimpleClass N)
    (adj : ∀ s u, moduleActionMatrix ℂ X (e u) (e s) = moduleActionMatrix ℂ X u s) :
    ∃ U : ModuleEquivalence D.Category M N, ∀ i : SimpleClass M, Nonempty (U.toFunctor.obj i.rep ≅ (e i).rep) := by
  let := D.spinHalfPairing hk
  exact module_equivalence_of_action_graph
    (fpDim_lt_two_of_coxeter (by omega) (D.spinHalf_dim hk)) (D.spinHalf_loop hk)
    (D.spinHalf_oneNew hk) (D.spinHalf_apart hk) (D.spinHalf_cover hk) ss tt e adj

/-- A simultaneous relabeling of the rows and columns of the generator
matrix detects module equivalence on the entire semisimple action. -/
theorem module_equiv_iff_spinHalf {M N : Type*}
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [Category* N] [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction D.Category M] [MonoidalLeftAction D.Category N]
    [LinearModuleCategory D.Category M ℂ] [LinearModuleCategory D.Category N ℂ]
    (ss : ∀ x : M, IsFiniteSemisimple x) (tt : ∀ y : N, IsFiniteSemisimple y)
    : Nonempty (ModuleEquivalence D.Category M N) ↔
      ∃ e : SimpleClass M ≃ SimpleClass N, ∀ s u,
        moduleActionMatrix ℂ X (e u) (e s) = moduleActionMatrix ℂ X u s := by
  constructor
  · rintro ⟨F⟩
    let : F.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
    exact ⟨SimpleClass.equivOfEquivalence F.toFunctor.asEquivalence,F.moduleActionMatrix_map ℂ X⟩
  · rintro ⟨e,h⟩
    obtain ⟨F,_⟩ := D.spinHalf_recognition hk ss tt e h
    exact ⟨F⟩

end RecouplingData
end CatLib.SlTwo
