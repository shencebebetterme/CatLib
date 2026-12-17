/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:34:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.DirectSum
public import CatLib.TensorCategory.Module.Components
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # Indecomposability of module categories (EGNO 7.3.6 and 7.6.8)

An equivalence with a product must have a zero factor. The factor categories
may be taken in the same universes as the module category, as for full
subcategories. The criterion below also works for arbitrary larger factors.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped ZeroObject CatLib.AbelianProduct CatLib.ModuleDirectSum CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (M : Type u) [Category.{v} M] [Abelian M] [MonoidalLeftAction C M]

/-- EGNO Definition 7.3.6, with a module equivalence from the direct sum. -/
def IsIndecomposableModuleCategory : Prop :=
  ∀ (A B : Type u) [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    [Linear k A] [Linear k B] [MonoidalLeftAction C A] [MonoidalLeftAction C B]
    [LinearModuleCategory C A k] [LinearModuleCategory C B k],
    ModuleEquivalence C (A × B) M → (∀ a : A, IsZero a) ∨ (∀ b : B, IsZero b)

variable {C M}

/-- Opposite factors of a direct sum have no morphisms between them after
translation. This gives a useful test without any hypothesis of exactness. -/
theorem zero_factor_of_translate_hom
    (connected : ∀ X Y : M, ¬ IsZero X → ¬ IsZero Y → ∃ (L : C) (f : L ⊙ₗ X ⟶ Y), f ≠ 0)
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [Linear k A] [Linear k B] [MonoidalLeftAction C A] [MonoidalLeftAction C B]
    [LinearModuleCategory C A k] [LinearModuleCategory C B k]
    (e : ModuleEquivalence C (A × B) M) : (∀ a : A, IsZero a) ∨ (∀ b : B, IsZero b) := by
  by_contra! pair
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := pair
  let X : A × B := (a, 0)
  let Y : A × B := (0, b)
  have hx : ¬ IsZero (e.toFunctor.obj X) := by
    intro z
    have eq := (IsZero.iff_id_eq_zero X).mp (IsZero.of_full_of_faithful_of_isZero e.toFunctor X z)
    exact ha ((IsZero.iff_id_eq_zero a).mpr (congrArg _root_.Prod.fst eq))
  have hy : ¬ IsZero (e.toFunctor.obj Y) := by
    intro z
    have eq := (IsZero.iff_id_eq_zero Y).mp (IsZero.of_full_of_faithful_of_isZero e.toFunctor Y z)
    exact hb ((IsZero.iff_id_eq_zero b).mpr (congrArg _root_.Prod.snd eq))
  obtain ⟨L, f, nf⟩ := connected _ _ hx hy
  let i := Functor.LeftLinear.μₗIso e.toFunctor L X
  have z : IsZero (L ⊙ₗ (0 : B)) := (actionLeft B L).map_isZero (isZero_zero B)
  have unique (p q : L ⊙ₗ X ⟶ Y) : p = q :=
    Prod.hom_ext ((isZero_zero A).eq_of_tgt p.1 q.1) (z.eq_of_src p.2 q.2)
  have h := congrArg e.toFunctor.map
    (unique (e.toFunctor.preimage (i.inv ≫ f)) (e.toFunctor.preimage (i.inv ≫ 0)))
  exact nf ((cancel_epi i.inv).mp (by simpa only [Functor.map_preimage] using h))

theorem indecomposable_of_translate_hom
    (connected : ∀ X Y : M, ¬ IsZero X → ¬ IsZero Y → ∃ (L : C) (f : L ⊙ₗ X ⟶ Y), f ≠ 0) :
    IsIndecomposableModuleCategory k C M :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ e => zero_factor_of_translate_hom k connected e

variable [RigidCategory C] [Linear k M] [EnoughProjectives C] [LinearModuleCategory C M k]
    (h : IsExactModuleAction C M)

namespace actionComponent
variable (o : ActionOrbit k h)

/-- A simple quotient of X and a simple subobject of Y are connected by a
translate. Exactness lets us lift this to a nonzero map from a translate of X. -/
theorem translate_hom {X Y : M} (x : actionComponent k h o X) (y : actionComponent k h o Y)
    (hx : ¬ IsZero X) (hy : ¬ IsZero Y) : ∃ (L : C) (f : L ⊙ₗ X ⟶ Y), f ≠ 0 := by
  obtain ⟨i, p, ep⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx
  obtain ⟨U, s, m, hm⟩ := (LocallyFinite.finite_length (k := k) Y).exists_simple_mono hy
  let j := SimpleClass.of U
  let q : j.rep ⟶ Y := (SimpleClass.repOfIso U).hom ≫ m
  have mq : Mono q := by unfold q; infer_instance
  have hi : Quotient.mk (actionOrbitSetoid k h) i = o := x i ⟨_, 𝟙 _, p, inferInstance, ep⟩
  have hj : Quotient.mk (actionOrbitSetoid k h) j = o := y j ⟨_, q, 𝟙 _, mq, inferInstance⟩
  have ij : ActionReachable C i j := Quotient.exact (hi.trans hj.symm)
  obtain ⟨L, f, ef⟩ := ij.exists_translate_epi k h
  have := (actionLeft_exact (M := M) L).2
  let g := (actionLeft M L).map p ≫ f
  have eg : Epi g := by unfold g; infer_instance
  refine ⟨L, g ≫ q, fun eq => Simple.not_isZero j.rep ?_⟩
  exact IsZero.of_mono_eq_zero q ((cancel_epi g).mp (by simpa using eq))

/-- The summands in (7.9) are indecomposable in the sense of Definition 7.3.6. -/
theorem indecomposable :
    letI := fullSubcategoryAction (actionComponent k h o) (stable k h o)
    IsIndecomposableModuleCategory k C (actionComponent k h o).FullSubcategory := by
  let := fullSubcategoryAction (actionComponent k h o) (stable k h o)
  apply indecomposable_of_translate_hom
  intro X Y hx hy
  let P := actionComponent k h o
  obtain ⟨L, f, nf⟩ := translate_hom k h o X.property Y.property
    (fun z => hx (IsZero.of_full_of_faithful_of_isZero P.ι X z))
    (fun z => hy (IsZero.of_full_of_faithful_of_isZero P.ι Y z))
  exact ⟨L, P.homMk f, fun eq => nf (congrArg (fun t => t.hom) eq)⟩

end actionComponent
end CatLib
