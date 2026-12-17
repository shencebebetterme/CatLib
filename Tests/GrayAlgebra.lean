/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:03:34 +08:00
-/
import CatLib.TwoCategory.Gray.Algebra.Identity
import CatLib.TwoCategory.Gray.Algebra.Ordered
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-! Regression tests for coherent algebra and module objects in Gray monoids. -/

namespace CatLib.TwoCategory.Gray
open CategoryTheory

section
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : MonoidStructure B}
    {A A' X : B} (S : Algebra G A) (T : Algebra G A')

example : S.regular.act = S.mul := rfl

example : (Algebra.unitModule G X).act = eqToHom (G.left_obj X) := rfl

example (F : S.Hom T) : F.regular.hom = F.hom := rfl

example (F H K : S.Hom T) (u : F ⟶ H) (v : H ⟶ K) :
    (Algebra.forgetHom S T).map (u ≫ v) = u.cell ≫ v.cell := rfl

example (M : S.LeftModule X) : M.id.hom = 𝟙 X := rfl

end

section
open scoped Pointwise

/-- All naturals are closed under multiplication, giving an algebra
in the Gray monoid of subsets with pointwise product. -/
def allNat : Algebra (Ordered.gray (Set ℕ)) ⟨Set.univ⟩ :=
  Ordered.algebra (Set.subset_univ _) (Set.subset_univ _)

/-- The underlying object of the free module on a singleton is its
set of natural multiples. -/
example (n : ℕ) :
    (Ordered.free allNat {n}).obj = (Set.univ : Set ℕ) * {n} := rfl

example : Ordered.freeFunctor allNat ⊣ Ordered.forget allNat :=
  Ordered.freeAdjunction allNat

example : ¬ Nonempty (allNat.LeftModule ⟨{1}⟩) := by
  rw [Ordered.module_iff]
  intro h
  have he : (2 : ℕ) ∈ (Set.univ : Set ℕ) * {1} := ⟨2, Set.mem_univ _, 1, rfl, mul_one _⟩
  have : (2 : ℕ) = 1 := h he
  contradiction

end

#print axioms MonoidStructure.map_assoc
#print axioms Pasting.disjoint
#print axioms Algebra.regular
#print axioms Algebra.unit
#print axioms Algebra.unitModule
#print axioms Algebra.id
#print axioms Algebra.LeftModule.id
#print axioms Algebra.homCategory
#print axioms Algebra.Hom.regular
#print axioms Algebra.Hom₂.regular
#print axioms Algebra.LeftModule.Hom₂.comp
#print axioms Ordered.algebra_iff
#print axioms Ordered.module_iff
#print axioms Ordered.moduleHomEquiv
#print axioms Ordered.freeAdjunction

end CatLib.TwoCategory.Gray
