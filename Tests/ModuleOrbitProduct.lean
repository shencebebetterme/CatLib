/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:51:08 +08:00
-/
import CatLib.FusionCategory.ModuleProduct
import CatLib.TwoCategory.Modules.Pi

/-! Checking arbitrary fields, independent universes and the empty product. -/

namespace ModuleOrbitProductTests
open CategoryTheory CatLib CatLib.TwoCategory MonoidalCategory
open scoped MonoidalLeftAction CategoryTheory.PiAbelian CatLib.SerreSubcategory
noncomputable section
universe v u w

section Products
variable {k : Type*} [Field k] {C : Type*} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] {n : ℕ} (D : Fin n → ModCat.{v,u} k C)

example (X : C) (m : ModCat.pi D) (i : Fin n) :
    (X ⊙ₗ m) i = X ⊙ₗ m i := rfl

example (m : ∀ i, D i) : IsFiniteSemisimple m :=
  PiAbelian.semisimple k (fun i => (D i).semisimple) m

example {T : Fin n → ModCat.{v,w} k C} (e : ∀ i, ModuleEquivalence C (D i) (T i))
    (m : ModCat.pi D) (i : Fin n) :
    ((ModuleEquivalence.piCongr e).toFunctor.obj m) i = (e i).toFunctor.obj (m i) := rfl

example (D : Fin 0 → ModCat.{v,u} k C) (X : ModCat.pi D) : Limits.IsZero X :=
  (Limits.IsZero.iff_id_eq_zero X).mpr (funext fun i => Fin.elim0 i)

end Products

section Orbits
variable (k : Type*) [Field k] (C : Type*) [Category.{v} C] [FusionCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

example (ss : ∀ m : M, IsFiniteSemisimple m) :
    ∃ (n : ℕ) (D : Fin n → ModCat.{v,w} k C),
      (∀ i, Nonempty (SimpleClass (D i))) ∧
      (∀ i, IsIndecomposableModuleCategory k C (D i)) ∧
      Nonempty (ModuleEquivalence C M (ModCat.pi D)) := by
  obtain ⟨n, D, cat, ab, lin, act, fin, lact, ne, sem, irr, E⟩ :=
    ModuleEquivalence.exists_pi k C ss
  refine ⟨n, fun i => ModCat.of k C (D i) (sem i), ne, ?_, E⟩
  change ∀ i, IsIndecomposableModuleCategory k C (D i)
  exact fun i =>
    (isIndecomposableModuleCategory_iff_simpleSupport (C := C) k (sem i)).mpr (irr i)

example [IsEmpty (SimpleClass M)] (h : IsExactModuleAction C M) :
    ∃ (D : Fin 0 → Type w) (_ : ∀ i, Category.{v} (D i))
      (_ : ∀ i, MonoidalLeftAction C (D i)),
      Nonempty (ModuleEquivalence C M (∀ i, D i)) := by
  let e : Fin 0 ≃ ActionOrbit k h := Equiv.equivOfIsEmpty _ _
  let S := fun i => actionComponent k h (e i)
  let d := (actionComponent.directSum k h).reindex e
  let (i : Fin 0) : MonoidalLeftAction C (S i).FullSubcategory :=
    fullSubcategoryAction (S i) (d.stable i)
  refine ⟨fun i => (S i).FullSubcategory, fun i => inferInstance, fun i => inferInstance, ⟨?_⟩⟩
  exact d.equivalence.inverse

end Orbits

#print axioms CategoryTheory.PiAbelian.finiteAbelian
#print axioms CategoryTheory.PiAbelian.semisimple
#print axioms ModCat.pi
#print axioms ModuleEquivalence.piCongr
#print axioms IsInternalModuleDirectSum.equivalence
#print axioms ModuleEquivalence.exists_pi

end
end ModuleOrbitProductTests
