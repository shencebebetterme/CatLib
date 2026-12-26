/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.CStar.Inner.
-/
module
public import Canon.Lemmas.TensorCat.CStar.Defs.Additional
public import Canon.Lemmas.TensorCat.CStar.Inner
public import Canon.Lemmas.TensorCat.EndScalar.Additional
public import Canon.Lemmas.TensorCat.SimpleClass.Additional

@[expose] public section
/-! # C*-categories: the Hermitian form on the morphisms out of a simple object -/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace FurtherNotions

open TensorCat

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [U : IsUnitaryFusion C]

/-- A unitary fusion category satisfies the two positivity laws. -/
instance isCStarCat : IsCStarCat C :=
  ⟨U.eq_zero_of_dagger_comp_self, fun _ _ => U.exists_comp_dagger_eq⟩

/-- A unitary fusion category is a C*-fusion category. -/
theorem isCStarFusion : IsCStarFusion C :=
  { U with cstarPositive := IsCStarCat.cstarPositive }

end FurtherNotions

namespace TensorCat

open DaggerCategory

/-- A unitary module category is locally finite and has finitely many classes of simple
objects. -/
theorem IsUnitaryModuleCategory.isLocallyFinite_and_finite (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryFusion C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction C M] [DaggerCategory M] [IsUnitaryModuleCategory C M] :
    IsLocallyFinite ℂ M ∧ Finite (SimpleClass M) := by
  have h1 : IsModuleCategory ℂ C M := IsUnitaryModuleCategory.toIsModuleCategory
  have h2 : IsFiniteAbelian ℂ M := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).1
  exact ⟨h1.toIsLocallyFinite, SimpleClass.finite_of_isFiniteAbelian ℂ M⟩

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [DaggerCategory D] [IsCStarCat D]

omit [IsCStarCat D] in
/-- The form is additive in its first variable. -/
theorem daggerInner_add_left {S Y : D} [Simple S] (u u' v : S ⟶ Y) :
    daggerInner (u + u') v = daggerInner u v + daggerInner u' v := by
  unfold daggerInner
  rw [Preadditive.add_comp, endScalar_add (bijective_algebraMap_end_of_simple' S)]

omit [IsCStarCat D] in
/-- The form is linear in its first variable. -/
theorem daggerInner_smul_left {S Y : D} [Simple S] (c : ℂ) (u v : S ⟶ Y) :
    daggerInner (c • u) v = c * daggerInner u v := by
  unfold daggerInner
  rw [Linear.smul_comp, endScalar_smul (bijective_algebraMap_end_of_simple' S)]

omit [IsLocallyFinite ℂ D] [IsCStarCat D] in
/-- The form vanishes when its first variable does. -/
theorem daggerInner_zero_left {S Y : D} [Simple S] (v : S ⟶ Y) :
    daggerInner (0 : S ⟶ Y) v = 0 := by
  unfold daggerInner
  rw [Limits.zero_comp, endScalar_zero]

omit [IsCStarCat D] in
/-- The form of a finite sum in the first variable. -/
theorem daggerInner_sum_left {S Y : D} [Simple S] {ι : Type*} (s : Finset ι) (u : ι → (S ⟶ Y))
    (v : S ⟶ Y) : daggerInner (∑ i ∈ s, u i) v = ∑ i ∈ s, daggerInner (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [daggerInner_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, daggerInner_add_left, ih]

end TensorCat
