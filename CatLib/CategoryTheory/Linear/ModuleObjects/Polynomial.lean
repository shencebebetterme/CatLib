/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:28:51 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.FiniteSpan
public import Mathlib.RingTheory.Polynomial.Basic

/-! # A polynomial obstruction to Proposition 3

The family at index i acts by X^i. Evaluating at a single regular family
gives a uniform degree bound for every element in the image of base change.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

namespace Families
open Polynomial MonoidalCategory
open scoped ModuleCat TensorProduct
variable (k : Type) [CommRing k] [Nontrivial k]

/-- A natural transformation on the induced functor that cannot come from a finite sum. -/
theorem missing :
    diagonal (k := k) (fun n : ℕ => (X : k[X])^n) ∉
      Set.range (baseChange k k[X] (𝟭 (Objects k ℕ))) := by
  intro e
  obtain ⟨P,hP,p⟩ := diagonal_finite _ e
  obtain ⟨s,hs,rfl⟩ := Submodule.fg_def.mp hP
  obtain ⟨n,h⟩ := Polynomial.span_of_finite_le_degreeLT hs
  have u := h (p n)
  rw [mem_degreeLT, degree_X_pow] at u
  exact lt_irrefl _ u

/-- Davydov §5, Proposition 3 fails in degree one, even over fields and
for the identity functor of a closed symmetric monoidal category. -/
theorem counterexample :
    Nonempty (Abelian (Objects k ℕ)) ∧
    Nonempty (𝟭 (Objects k ℕ)).Monoidal ∧
    Nonempty ((𝟭 (Objects k ℕ)).LeftLinear (ModuleCat.{0} k)) ∧
    PreservesFiniteColimits (𝟭 (Objects k ℕ)) ∧
    (∀ Y : Objects k ℕ, PreservesFiniteColimits (tensorLeft Y) ∧
      PreservesFiniteColimits (tensorRight Y)) ∧
    ¬Function.Surjective (baseChange k k[X] (𝟭 (Objects k ℕ))) := by
  obtain ⟨a,b,c,d,e⟩ := hypotheses k ℕ
  exact ⟨a,b,c,d,e,fun h => missing k (h _)⟩

end Families

end CatLib.ModuleObjects
