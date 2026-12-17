/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.LinearTransformations
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # The underlying end for central induction

In a split fusion category, a natural transformation between two additive linear
functors is specified by arbitrary components at the simple representatives.
Consequently the sum of the objects `(S ⊗ V) ⊗ Sᘁ` represents the families
`A ⊗ T ⟶ T ⊗ V` natural in `T`.
-/

@[expose] public section
noncomputable section

namespace CatLib.FusionCenter

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsMultifusionCategory k C]

attribute [local instance] Abelian.hasFiniteBiproducts

section Components

variable {D : Type*} [Category* D] [Abelian D] [Linear k D]
  (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

omit [IsAlgClosed k] [Linear k D] [F.Linear k] in
include k in
theorem map_ext_simple {X : C} {Y : D} {f g : F.obj X ⟶ Y}
    (h : ∀ (i : SimpleClass C) (a : i.rep ⟶ X), F.map a ≫ f = F.map a ≫ g) : f = g :=
  Semisimple.map_ext_simple F (IsMultifusionCategory.semisimple (k := k) X) h

include k in
theorem exists_component_on_simples (u : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep) (X : C) :
    ∃ t : F.obj X ⟶ G.obj X, ∀ (i : SimpleClass C) (a : i.rep ⟶ X),
      F.map a ≫ t = u i ≫ G.map a :=
  Semisimple.exists_component_on_simples F G u
    (Semisimple.natural_on_split_simples k (split_of_isAlgClosed C k) F G u) X
    (IsMultifusionCategory.semisimple (k := k) X)

/-- Evaluation on the simples identifies `Nat(F,G)` with `∏ᵢ Hom(F(Sᵢ),G(Sᵢ))`. -/
def natTransSimpleEquiv : (F ⟶ G) ≃ (∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep) := by
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) F G
  exact ⟨fun a i => a.app i.rep, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

end Components

variable [Fintype (SimpleClass C)]

/-- The concrete object representing the underlying end for central induction. -/
def inductionEnd (V : C) := ⨁ (fun i : SimpleClass C => (i.rep ⊗ V) ⊗ i.repᘁ)

/-- Maps to the end object correspond to natural families moving the test object
past an arbitrary tensor factor. -/
def inductionEndEquiv (A V : C) :
    (A ⟶ inductionEnd V) ≃ (tensorLeft A ⟶ tensorRight V) := by
  let W (i : SimpleClass C) := (i.rep ⊗ V) ⊗ i.repᘁ
  let e : (A ⟶ ⨁ W) ≃ (∀ i : SimpleClass C, A ⟶ W i) := {
    toFun := fun f i => f ≫ biproduct.π W i
    invFun := fun g => biproduct.lift g
    left_inv := fun _ => by ext; simp
    right_inv := fun _ => by funext; simp }
  exact e.trans ((Equiv.piCongrRight (fun (i : SimpleClass C) => (tensorRightHomEquiv A i.rep (i.repᘁ) (i.rep ⊗ V)).symm)).trans
    (natTransSimpleEquiv k (tensorLeft A) (tensorRight V)).symm)

end CatLib.FusionCenter
