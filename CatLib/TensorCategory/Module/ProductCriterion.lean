/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:04:57 +08:00
-/
module

public import CatLib.CategoryTheory.ProductZero
public import CatLib.TensorCategory.Module.Irreducible
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Products of exact module categories

An exact action is indecomposable precisely when all simple classes
lie in one orbit (allowing the empty category). In this case even a
product decomposition into categories without specified linear or
abelian structure has a zero factor. See EGNO, §§7.3 and 7.6.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped ZeroObject CatLib.AbelianProduct CatLib.ModuleDirectSum
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (ex : IsExactModuleAction C M)

include k ex

/-- If every simple reaches every other simple, any two nonzero
objects belong to the same component. -/
theorem translate_hom_of_reachable
    (reach : ∀ i j : SimpleClass M, ActionReachable C i j)
    (X Y : M) (hx : ¬ IsZero X) (hy : ¬ IsZero Y) :
    ∃ (L : C) (f : L ⊙ₗ X ⟶ Y), f ≠ 0 := by
  obtain ⟨i, _⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx
  let o : ActionOrbit k ex := Quotient.mk _ i
  have all (A : M) : actionComponent k ex o A :=
    fun j _ => Quotient.sound (s := actionOrbitSetoid k ex) (reach j i)
  exact actionComponent.translate_hom k ex o (all X) (all Y) hx hy

theorem isIndecomposableModuleCategory_iff_reachable :
    IsIndecomposableModuleCategory k C M ↔ ∀ i j : SimpleClass M, ActionReachable C i j :=
  ⟨fun h => h.reachable k ex, fun r =>
    indecomposable_of_translate_hom k (translate_hom_of_reachable k ex r)⟩

/-- The action has at most one orbit exactly when no two nonzero
submodules split off as an internal direct sum. The zero module is allowed. -/
theorem isIndecomposableModuleCategory_iff_subsingleton_orbits :
    IsIndecomposableModuleCategory k C M ↔ Subsingleton (ActionOrbit k ex) := by
  rw [isIndecomposableModuleCategory_iff_reachable k ex]
  constructor
  · intro reach
    constructor
    intro o p
    induction o, p using Quotient.inductionOn₂ with
    | _ i j => exact Quotient.sound (reach i j)
  · intro s i j
    exact Quotient.exact (s.elim (Quotient.mk _ i) (Quotient.mk _ j))

/-- Arbitrary product decompositions of a linear indecomposable module
category. The factors inherit zero objects from the source. -/
theorem IsIndecomposableModuleCategory.products
    (h : IsIndecomposableModuleCategory k C M)
    {A B : Type*} [Category* A] [Category* B]
    [MonoidalLeftAction C A] [MonoidalLeftAction C B]
    (F : M ⥤ A × B) [F.IsEquivalence] [F.LeftLinear C] :
    (∀ a : A, IsZero a) ∨ (∀ b : B, IsZero b) := by
  by_contra! pair
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := pair
  let O := F.obj 0
  let e := F.asEquivalence
  let X := e.inverse.obj (a,O.2)
  let Y := e.inverse.obj (O.1,b)
  have hx : ¬ IsZero X := fun z => ha (IsZero.factors
    (IsZero.of_full_of_faithful_of_isZero e.inverse (a,O.2) z)).1
  have hy : ¬ IsZero Y := fun z => hb (IsZero.factors
    (IsZero.of_full_of_faithful_of_isZero e.inverse (O.1,b) z)).2
  obtain ⟨L,f,nf⟩ := translate_hom_of_reachable k ex (h.reachable k ex) X Y hx hy
  have z : IsZero O := IsZero.of_full_of_faithful_of_isZero e.inverse O
    ((isZero_zero M).of_iso (e.unitIso.app 0).symm)
  have zl : IsZero (L ⊙ₗ O) := z.of_iso
    (Functor.LeftLinear.μₗIso F L 0 ≪≫ F.mapIso ((actionLeft M L).map_isZero (isZero_zero M)).isoZero)
  let i : L ⊙ₗ (a,O.2) ≅ F.obj (L ⊙ₗ X) :=
    (actionLeft (A × B) L).mapIso (e.counitIso.app (a,O.2)).symm ≪≫
      Functor.LeftLinear.μₗIso F L X
  let j : F.obj Y ≅ (O.1,b) := e.counitIso.app (O.1,b)
  apply nf
  apply F.map_injective
  apply (cancel_epi i.hom).mp
  apply (cancel_mono j.hom).mp
  exact Prod.hom_ext ((IsZero.factors z).1.eq_of_tgt _ _) ((IsZero.factors zl).2.eq_of_src _ _)

/-- For exact actions the product criterion may quantify over arbitrary
module categories. Restricting to linear abelian factors gives the same test. -/
theorem isIndecomposableModuleCategory_iff_products :
    IsIndecomposableModuleCategory k C M ↔
      ∀ (A B : Type u) [Category.{v} A] [Category.{v} B]
        [MonoidalLeftAction C A] [MonoidalLeftAction C B]
        (F : M ⥤ A × B) [F.IsEquivalence] [F.LeftLinear C],
          (∀ a : A, IsZero a) ∨ (∀ b : B, IsZero b) := by
  constructor
  · intro h A B _ _ _ _ F _ _
    exact h.products k ex F
  · intro h A B _ _ _ _ _ _ _ _ _ _ e
    exact h A B e.inverse.toFunctor

end CatLib
