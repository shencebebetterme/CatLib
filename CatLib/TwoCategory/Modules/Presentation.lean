/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:17:57 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Semisimple

/-! # Separable algebra presentations as bicategorical equivalences

A module equivalence gives an equivalence of objects of `ModCat k C`.
In the reverse direction a bicategorical equivalence exhibits a strong
module functor whose underlying functor is an equivalence. We apply the
criterion to the algebra presentation of a finite module category.

See EGNO §7.10 on internal endomorphism algebras, and Douglas–Reutter,
*Fusion 2-categories and a state-sum invariant for 4-manifolds*, §1.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory MonoidalCategory
universe v u w t

section
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C]
    {M N : ModCat.{v,u} k C}

/-- The underlying module equivalence `E` and its mate inverse lift to
an equivalence `M ≌ N` in the bicategory of modules. -/
def ofModuleEquivalence (E : ModuleEquivalence C M N) : Bicategory.Equivalence M N := by
  letI : E.toFunctor.Linear k := ModuleFunctor.linearOfAction k E.toModuleFunctor
  let F : M ⟶ N := ⟨E.toModuleFunctor, ModuleFunctor.equiv_rightExactLinear k E⟩
  let G : N ⟶ M := ⟨E.inverse.toModuleFunctor, ModuleFunctor.inverse_rightExactLinear k E⟩
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (f := F) (g := G)
    (ObjectProperty.isoMk _ E.unitIso) (ObjectProperty.isoMk _ E.counitIso)

/-- The forward leg `E.hom` is a module functor inducing an equivalence. -/
def toModuleEquivalence (E : Bicategory.Equivalence M N) : ModuleEquivalence C M N := by
  let U := (rightExactModuleFunctor C M M k).ι ⋙ ModuleFunctor.forget
  let V := (rightExactModuleFunctor C N N k).ι ⋙ ModuleFunctor.forget
  let e := CategoryTheory.Equivalence.mk E.hom.obj.toFunctor E.inv.obj.toFunctor
    (U.mapIso E.unit) (V.mapIso E.counit)
  exact { E.hom.obj with isEquivalence := inferInstanceAs e.functor.IsEquivalence }

/-- Object equivalence in `ModCat k C` is exactly module equivalence. -/
theorem equivalent_iff (M N : ModCat.{v,u} k C) :
    Nonempty (Bicategory.Equivalence M N) ↔ Nonempty (ModuleEquivalence C M N) :=
  ⟨Nonempty.map toModuleEquivalence, Nonempty.map ofModuleEquivalence⟩

end

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MultifusionCategory k C]

/-- The module category of right `A`-modules, with the action
`X ⊙ₗ m` given by left tensoring. -/
def ofAlgebra (A : Mon C) (s : IsSeparableAlgebraObject A.X) :
    ModCat.{v,max u v} k C := by
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  letI : LinearModuleCategory C (RightModules A.X) k := {
    additive_left _ := inferInstance
    linear_left _ := inferInstance
    linear_right _ := inferInstance
    rightExact_right _ := inferInstance
    leftExact_right _ := by
      let (X : C) : Projective X :=
        projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
      exact (exact_of_all_projective _).1 }
  exact of k C (RightModules A.X)
    (RightModules.semisimple A.X k (IsMultifusionCategory.semisimple (k := k)) s)

/-- Each object `M` has a presentation `M ≌ ModCat.ofAlgebra k A s` by
a separable algebra in `C`. We choose the object universe to contain the
category of right modules. -/
theorem exists_algebra_presentation [IsAlgClosed k] [CharZero k]
    (M : ModCat.{v,max u v} k C) :
    ∃ A : Mon C, ∃ s : IsSeparableAlgebraObject A.X,
      Nonempty (Bicategory.Equivalence M (ofAlgebra k A s)) := by
  obtain ⟨A, ⟨E⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := C) (M := M) k
  let := Abelian.hasFiniteBiproducts (C := M)
  let : E.toFunctor.asEquivalence.symm.functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have sep := CanonicalAlgebra.separable_of_semisimple_modules k A
    (isFiniteSemisimple_of_equivalence E.toFunctor.asEquivalence.symm M.semisimple)
  exact ⟨A, sep, ⟨ofModuleEquivalence (M := M) (N := ofAlgebra k A sep) E⟩⟩

end CatLib.TwoCategory.ModCat
