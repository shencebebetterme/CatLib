/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MixedTwo.Category
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MinimumAlgebra

/-! # The two mixed module classes in §7.1

For an action with the mixed numerical data the degree-one case is
regular. Otherwise the two minimum objects have internal ends with
underlying objects `𝟙 ⊞ X₁` and `𝟙 ⊞ X₂`. The two-summand algebra
argument and reconstruction identify all actions in the latter case.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.MixedTwo
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits Matrix
open scoped goldenRatio MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

universe v
variable {C M N T : Type*} [Category.{v} C] [FusionCategory ℂ C]
    [Category.{v} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]
    [Category.{v} N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N ℂ] [Fintype (SimpleClass N)]
    [Category.{v} T] [Abelian T] [Linear ℂ T] [MonoidalLeftAction C T]
    [LinearModuleCategory C T ℂ] [Fintype (SimpleClass T)]
    {e : Fin 7 ≃ SimpleClass C} (R : Rules e)

namespace Mixed
local instance : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
variable (D : Mixed e M)
local notation "A" => matrices (M := M) e

include R in
/-- A simple object of degree one reconstructs the regular module. -/
theorem regular_of_one (i : SimpleClass M) (hi : D.p i = (1,0)) :
    Nonempty (ModuleEquivalence C M C) := by
  have h := numerical R D
  have c := h.constant i i
  norm_num [a, b, hi, h.unit, Matrix.one_apply] at c
  have n₁ := h.nonneg 1 i i
  have n₂ := h.nonneg 2 i i
  have n₃ := h.nonneg 3 i i
  have n₄ := h.nonneg 4 i i
  have n₅ := h.nonneg 5 i i
  have n₆ := h.nonneg 6 i i
  have z (s : Fin 7) : A s i i = if s = 0 then 1 else 0 := by
    fin_cases s
    · change A 0 i i = 1
      rw [h.unit]; simp
    all_goals norm_num; omega
  let f (m : M) := fusionWitness (C := C) ℂ i.rep m
  obtain ⟨w⟩ := Actions.internal_end_iso e D.ss i (f i.rep) (𝟙_ C) (fun s => by
    rw [← (Linear.homCongr ℂ (Iso.refl (e s).rep) R.unitIso).finrank_eq,
      simpleClass_hom_finrank, e.injective.eq_iff]
    apply Int.ofNat_injective
    simpa [matrices, moduleActionMatrix] using z s)
  exact rank24_regular D.ss D.irr i f w

omit [Fintype (SimpleClass M)] [LinearModuleCategory C M ℂ] in
include R in
private theorem convert_diagonal (s : Fin 7) (i : SimpleClass M)
    (v : ∀ t, A t i i = (if t = 0 then 1 else 0) + (if t = s then 1 else 0)) :
    ProfileIIDiagonal (e s).rep i := by
  intro j
  obtain ⟨t, rfl⟩ := e.surjective j
  have hu : SimpleClass.of (𝟙_ C) = e 0 := R.unit.symm
  rw [hu, SimpleClass.of_rep, e.injective.eq_iff, e.injective.eq_iff]
  by_cases h : t = 0 <;> by_cases g : t = s <;> simpa [h, g, matrices] using v t

include R in
/-- The regular case or the two specified diagonal columns. -/
theorem regular_or_odd :
    Nonempty (ModuleEquivalence C M C) ∨
    ∃ i j : SimpleClass M, i ≠ j ∧ D.p i = (1,1) ∧ D.p j = (1,1) ∧
      ProfileIIDiagonal (e 1).rep i ∧ ProfileIIDiagonal (e 2).rep j := by
  rcases (numerical R D).minima with ⟨i, hi⟩ | ⟨i, j, ne, hi, hj, fi, fj⟩
  · exact Or.inl (regular_of_one R D i hi)
  exact Or.inr ⟨i, j, ne, hi, hj, convert_diagonal R 1 i fi, convert_diagonal R 2 j fj⟩

include R D in
/-- All nonregular mixed actions are equivalent. The equivalence
intertwines the action of the entire fusion category. -/
theorem equivalent_of_nonregular (E : Mixed e N)
    (dn : ¬ Nonempty (ModuleEquivalence C M C))
    (en : ¬ Nonempty (ModuleEquivalence C N C)) :
    Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨i, _, _, _, _, di, _⟩ := (regular_or_odd R D).resolve_left dn
  obtain ⟨j, _, _, _, _, dj, _⟩ := (regular_or_odd R E).resolve_left en
  have d : 1 < fusionFPDim ℂ (e 1).rep := by
    rw [R.dim_one 1 (.inl rfl)]
    linarith [Real.goldenRatio_pos]
  have p : Module.finrank ℂ ((e 1).rep ⊗ (e 1).rep ⟶ 𝟙_ C) = 1 := by
    rw [← (Linear.homCongr ℂ (Iso.refl ((e 1).rep ⊗ (e 1).rep)) R.unitIso).finrank_eq,
      ← simple_hom_finrank_swap ℂ (e 0).rep]
    exact (R.square 1 (.inl rfl) 0).trans rfl
  have q : Module.finrank ℂ ((e 1).rep ⊗ (e 1).rep ⟶ (e 1).rep) = 1 := by
    rw [← simple_hom_finrank_swap ℂ (e 1).rep]
    exact (R.square 1 (.inl rfl) 1).trans rfl
  exact theorem7_1_of_diagonals d p q D.ss E.ss D.irr E.irr i j di dj

include R D in
/-- Among any three mixed actions two have equivalent module categories. -/
theorem at_most_two (E : Mixed e N) (F : Mixed e T) :
    Nonempty (ModuleEquivalence C M N) ∨ Nonempty (ModuleEquivalence C M T) ∨
    Nonempty (ModuleEquivalence C N T) := by
  by_cases m : Nonempty (ModuleEquivalence C M C)
  · obtain ⟨m⟩ := m
    by_cases n : Nonempty (ModuleEquivalence C N C)
    · exact .inl ⟨m.trans n.some.inverse⟩
    by_cases t : Nonempty (ModuleEquivalence C T C)
    · exact .inr (.inl ⟨m.trans t.some.inverse⟩)
    exact .inr (.inr (equivalent_of_nonregular R E F n t))
  by_cases n : Nonempty (ModuleEquivalence C N C)
  · by_cases t : Nonempty (ModuleEquivalence C T C)
    · exact .inr (.inr ⟨n.some.trans t.some.inverse⟩)
    exact .inr (.inl (equivalent_of_nonregular R D F m t))
  exact .inl (equivalent_of_nonregular R D E m n)

end Mixed
end CatLib.MoritaClassification.MixedTwo
