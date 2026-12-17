/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:48:17 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Lifting multiplicative isomorphisms of algebra objects -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonObj

/-- A multiplicative isomorphism of the carriers of unital algebra objects
preserves the unit, so it lifts to an isomorphism of algebra objects. -/
def algebraIsoOfMul {C : Type*} [Category* C] [MonoidalCategory C] {A B : Mon C}
    (e : A.X ≅ B.X) (mul : μ[A.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[B.X]) : A ≅ B := by
  have eq : MonObj.ofIso e = B.mon := by
    apply MonObj.ext
    change (e.inv ⊗ₘ e.inv) ≫ μ[A.X] ≫ e.hom = μ[B.X]
    simp [mul, ← Category.assoc, tensorHom_comp_tensorHom]
  exact Mon.mkIso e (congrArg (fun s : MonObj B.X => s.one) eq) mul

end CatLib
