/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:44:15 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.FiniteFiberFunctor
public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Module.Indecomposable
public import CatLib.TensorCategory.Module.DualExactAction
public import CatLib.Models.FiniteVectorSpaces

/-! # The module category of vector spaces attached to a fiber functor

A separate copy of the finite-dimensional vector spaces for each fiber functor
allows two different actions on vector spaces to occur in one statement.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFiberFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] (P : FiniteFiberFunctor k C)

/-- Finite-dimensional vector spaces with the action induced by `P`. -/
def Vec (_P : FiniteFiberFunctor k C) := FGModuleCat.{u} k

namespace Vec

instance category : Category.{u} (Vec P) :=
  inferInstanceAs (Category (FGModuleCat.{u} k))

instance abelian : Abelian (Vec P) :=
  inferInstanceAs (Abelian (FGModuleCat.{u} k))

instance linear : Linear k (Vec P) :=
  inferInstanceAs (Linear k (FGModuleCat.{u} k))

instance finiteAbelian : FiniteAbelianCategory k (Vec P) :=
  FiniteVectorSpaces.finiteAbelian k

/-- Forget only the choice of action. -/
def equivalence : Vec P ≌ FGModuleCat.{u} k := CategoryTheory.Equivalence.refl

instance equivalence_linear : (equivalence P).functor.Linear k :=
  inferInstanceAs ((𝟭 (FGModuleCat.{u} k)).Linear k)

/-- Restriction of the regular tensor action along the given fiber functor. -/
instance action : MonoidalLeftAction C (Vec P) :=
  RestrictAction.action P.F (FGModuleCat.{u} k)

instance linearModuleCategory : LinearModuleCategory C (Vec P) k := by
  let := regularLinearModuleCategory (C := FGModuleCat.{u} k) k
  exact {
    additive_left X := inferInstanceAs (actionLeft (FGModuleCat.{u} k) (P.F.obj X)).Additive
    linear_left X := inferInstanceAs ((actionLeft (FGModuleCat.{u} k) (P.F.obj X)).Linear k)
    linear_right m := inferInstanceAs ((P.F ⋙ actionRight (FGModuleCat.{u} k) ((equivalence P).functor.obj m)).Linear k)
    leftExact_right m := inferInstanceAs (PreservesFiniteLimits
      (P.F ⋙ actionRight (FGModuleCat.{u} k) ((equivalence P).functor.obj m)))
    rightExact_right m := inferInstanceAs (PreservesFiniteColimits
      (P.F ⋙ actionRight (FGModuleCat.{u} k) ((equivalence P).functor.obj m))) }

/-- Every vector space is projective, so this action is exact in every characteristic. -/
theorem exact : IsExactModuleAction C (Vec P) :=
  fun _ _ _ => FiniteVectorSpaces.projective k _

/-- The one-dimensional space, viewed in this copy of the category. -/
def line : Vec P := FGModuleCat.of k k

instance simple_line : Simple (line P) := FiniteVectorSpaces.simple_line k

theorem nonzero : ¬ IsZero (line P) := Simple.not_isZero _

instance uniqueSimple : Unique (SimpleClass (Vec P)) :=
  ⟨⟨SimpleClass.of (line P)⟩, FiniteVectorSpaces.simpleClass_eq_line k⟩

/-- A nonzero morphism between any two nonzero spaces factors through the simple line.
This rules out a nontrivial direct sum of module categories. -/
theorem indecomposable : IsIndecomposableModuleCategory k C (Vec P) := by
  apply indecomposable_of_translate_hom
  intro X Y hx hy
  obtain ⟨i, p, ep⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx
  obtain ⟨U, s, m, hm⟩ := (LocallyFinite.finite_length (k := k) Y).exists_simple_mono hy
  have hi : i = SimpleClass.of U := Subsingleton.elim _ _
  subst i
  let q := (SimpleClass.repOfIso U).hom ≫ m
  let f := (λₗ[C] X).hom ≫ p
  have : Epi f := by unfold f; infer_instance
  have : Mono q := by unfold q; infer_instance
  refine ⟨𝟙_ C, f ≫ q, fun h => Simple.not_isZero (SimpleClass.of U).rep ?_⟩
  exact IsZero.of_mono_eq_zero q ((cancel_epi f).mp (by simpa using h))

end Vec
end CatLib.FiniteFiberFunctor
