/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:46:44 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SerreSupport
public import CatLib.FusionCategory.ModuleProductCriterion
public import CatLib.TensorCategory.Module.FiniteProduct
public import CatLib.TensorCategory.Module.InternalProduct

/-! # Finite semisimple module categories as products of their orbits

The components in EGNO, §7.6, are finite semisimple when the original
module category is. Each is nonzero and indecomposable. Relabeling the
orbits by a finite type in the smallest universe keeps both the object
and morphism universes of the product unchanged. In particular, when
there are no simple classes, the family of factors is empty.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CatLib.SerreSubcategory CategoryTheory.PiAbelian
set_option backward.isDefEq.respectTransparency false
universe v w

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

namespace actionComponent
variable (h : IsExactModuleAction C M) (o : ActionOrbit k h)

/-- The simple class represented by any member of an orbit belongs to its component. -/
theorem nonempty_simpleClass : Nonempty (SimpleClass (actionComponent k h o).FullSubcategory) := by
  let P := actionComponent k h o
  let x : P.FullSubcategory :=
    ⟨o.out.rep, (simpleSupportIn_rep_iff _ _).mpr (Quotient.out_eq o)⟩
  let : Simple x := @Functor.simple_of_simple_obj _ _ _ _ _ _ P.ι _ _ _ _ x
    (inferInstanceAs (Simple o.out.rep))
  exact ⟨SimpleClass.of x⟩

variable [FiniteAbelianCategory k M] (ss : ∀ m : M, IsFiniteSemisimple m)

include ss in
/-- Every orbit retains finite abelianity and semisimplicity. -/
theorem finiteSemisimple :
    FiniteAbelianCategory k (actionComponent k h o).FullSubcategory ∧
    ∀ x : (actionComponent k h o).FullSubcategory, IsFiniteSemisimple x := by
  have a := simpleSupport.of_eq k ss (P := actionComponent k h o)
    (simpleSupportIn_eq ss {i | Quotient.mk (actionOrbitSetoid k h) i = o})
  exact ⟨a.1, a.2.1⟩

include ss in
/-- The semisimple support criterion holds for each orbit. -/
theorem indecomposableSemisimple :
    letI := fullSubcategoryAction (actionComponent k h o) (stable k h o)
    IsIndecomposableSemisimpleAction (C := C) (M := (actionComponent k h o).FullSubcategory) := by
  let := fullSubcategoryAction (actionComponent k h o) (stable k h o)
  let := linearModuleCategory k h o
  exact (isIndecomposableModuleCategory_iff_simpleSupport k
    (finiteSemisimple k h o ss).2).mp (indecomposable k h o)

end actionComponent

variable (C) [FiniteAbelianCategory k M]

/-- A finite semisimple module category is module equivalent to the product
of a finite family of nonzero indecomposable finite semisimple module categories. -/
theorem ModuleEquivalence.exists_pi (ss : ∀ m : M, IsFiniteSemisimple m) :
    ∃ (n : ℕ) (D : Fin n → Type w) (_ : ∀ i, Category.{v} (D i))
      (_ : ∀ i, Abelian (D i)) (_ : ∀ i, Linear k (D i))
      (_ : ∀ i, MonoidalLeftAction C (D i)) (_ : ∀ i, FiniteAbelianCategory k (D i))
      (_ : ∀ i, LinearModuleCategory C (D i) k),
      (∀ i, Nonempty (SimpleClass (D i))) ∧
      (∀ i, ∀ m : D i, IsFiniteSemisimple m) ∧
      (∀ i, IsIndecomposableSemisimpleAction (C := C) (M := D i)) ∧
      Nonempty (ModuleEquivalence C M (∀ i, D i)) := by
  let h : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  let := FiniteAbelianCategory.finite_simples (C := M) (k := k)
  let n := Nat.card (ActionOrbit k h)
  let e : Fin n ≃ ActionOrbit k h := (Finite.equivFin _).symm
  let S := fun i => actionComponent k h (e i)
  let D := fun i => (S i).FullSubcategory
  let d := (actionComponent.directSum k h).reindex e
  let (i : Fin n) : MonoidalLeftAction C (D i) := fullSubcategoryAction (S i) (d.stable i)
  refine ⟨n, D, fun i => inferInstance, fun i => inferInstance, fun i => inferInstance,
    fun i => inferInstance, fun i => (actionComponent.finiteSemisimple k h (e i) ss).1,
    fun i => actionComponent.linearModuleCategory k h (e i),
    fun i => actionComponent.nonempty_simpleClass k h (e i),
    fun i => (actionComponent.finiteSemisimple k h (e i) ss).2,
    fun i => actionComponent.indecomposableSemisimple k h (e i) ss, ⟨?_⟩⟩
  exact d.equivalence.inverse

end CatLib
