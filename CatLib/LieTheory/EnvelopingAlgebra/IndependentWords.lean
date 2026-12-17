/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:07:38 +08:00
-/
module

public import CatLib.HopfAlgebra.EnvelopingPBW

/-! # Independence of ordered monomials in the universal enveloping algebra -/

@[expose] public section

namespace CatLib.LieTheory

open UniversalEnvelopingAlgebra UniversalEnvelopingAlgebra.Ordered

/-- The products of basis elements indexed by nondecreasing words are linearly
independent in the enveloping algebra (Kirillov, Theorem 5.11). Acting on the empty
word sends the product indexed by `w` to the coordinate vector at `w`. -/
theorem orderedWords_linearIndependent {K L I : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LinearOrder I] [WellFoundedLT I] (b : Module.Basis I K L) :
    LinearIndependent K (fun w : Word I => (w.val.map (fun i => ι K (b i))).prod) := by
  let ρ := lift K (representation b)
  let empty : Words K I := word K ⟨[], by simp⟩
  have recover (l : List I) (hl : l.Pairwise (· ≤ ·)) :
      ρ (l.map (fun i => ι K (b i))).prod empty = word K ⟨l, hl⟩ := by
    induction l with
    | nil => simp [empty]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih hl.tail]
      change lift K (representation b) (ι K (b i)) _ = _
      rw [lift_ι_apply]
      exact action_prepend b i ⟨l, hl.tail⟩ hl
  let eval := (LinearMap.applyₗ (R := K) (M₂ := Words K I) empty).comp ρ.toLinearMap
  apply LinearIndependent.of_comp eval
  have h : eval ∘ (fun w : Word I => (w.val.map (fun i => ι K (b i))).prod) = word K := by
    funext w
    exact recover w.val w.property
  rw [h]
  exact Finsupp.linearIndependent_single_one K (Word I)

end CatLib.LieTheory
