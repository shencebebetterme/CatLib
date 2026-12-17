/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:44:58 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Algebra.Equiv

/-! # Scalar comparison of isomorphisms from a split Schur object -/

@[expose] public section
namespace CatLib
open CategoryTheory

/-- If End(X) = k via the scalar map, every automorphism of X is a unit scalar. -/
theorem exists_unit_smul_id {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {X : C} (h : Function.Bijective (algebraMap k (End X))) (e : X ≅ X) :
    ∃ j : kˣ, e.hom = (j : k) • 𝟙 X := by
  let t := (Units.mapEquiv (AlgEquiv.ofBijective (Algebra.ofId k (End X)) h).toMulEquiv).trans (Aut.unitsEndEquivAut X)
  obtain ⟨j, hj⟩ := t.surjective (Aut.of e)
  have eq := congrArg (fun a : Aut X => a.asIso.hom) hj
  change (algebraMap k (End X) (j : k)).asHom = e.hom at eq
  exact ⟨j, by simpa [Algebra.algebraMap_eq_smul_one] using eq.symm⟩

/-- For End(X) = k any two isomorphisms X ≅ Y differ by a unit scalar. -/
theorem exists_unit_smul_iso {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {X Y : C} (h : Function.Bijective (algebraMap k (End X))) (p q : X ≅ Y) :
    ∃ r : kˣ, p.hom = (r : k) • q.hom := by
  obtain ⟨r, hr⟩ := exists_unit_smul_id h (p ≪≫ q.symm)
  exact ⟨r, by simpa [Linear.smul_comp] using congrArg (· ≫ q.hom) hr⟩

end CatLib
