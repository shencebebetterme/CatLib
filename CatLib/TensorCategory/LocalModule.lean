/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Condensation.FreeLocal
public import CatLib.TensorCategory.Condensation.LocalBraiding
public import CatLib.TensorCategory.Module.FiniteModules

/-! # Local modules as a full subcategory of the right module category

A local module is a right module on which monodromy disappears under the action.
Here we work with its underlying arrows, in particular when a module is obtained
by free induction from the centralizer of the algebra (DMNO §3.5).
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory MonObj
namespace CatLib.LocalModules

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] {M N P : LocalModules A}

/-- A local action determines a local module. -/
def ofAction {X : C} (r : RightModuleObject A X)
    (h : (β_ X A).hom ≫ (β_ A X).hom ≫ r.act = r.act) : LocalModules A :=
  ⟨RightModules.ofAction r, by
    change ((β_ X A).hom ≫ (β_ A X).hom) ≫ r.act = r.act
    rwa [Category.assoc]⟩

theorem act_one (M : LocalModules A) :
    M.obj.A ◁ η[A] ≫ M.obj.a = (ρ_ M.obj.A).hom := M.obj.action.unit

theorem act_mul (M : LocalModules A) :
    M.obj.A ◁ μ[A] ≫ M.obj.a =
      (α_ M.obj.A A A).inv ≫ M.obj.a ▷ A ≫ M.obj.a := M.obj.action.assoc

theorem act_local (M : LocalModules A) :
    (β_ M.obj.A A).hom ≫ (β_ A M.obj.A).hom ≫ M.obj.a = M.obj.a := by
  erw [← Category.assoc]
  exact M.property

/-- Bundle an intertwiner of actions. -/
def homMk (f : M.obj.A ⟶ N.obj.A) (h : M.obj.a ≫ f = f ▷ A ≫ N.obj.a) : M ⟶ N :=
  ⟨⟨f, h.symm⟩⟩

theorem hom_comm (f : M ⟶ N) : M.obj.a ≫ f.hom.f = f.hom.f ▷ A ≫ N.obj.a :=
  f.hom.h.symm

theorem hom_ext {f g : M ⟶ N} (h : f.hom.f = g.hom.f) : f = g :=
  (forget A).map_injective h

theorem comp_val (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom.f = f.hom.f ≫ g.hom.f := rfl

theorem id_val (M : LocalModules A) : (𝟙 M : M ⟶ M).hom.f = 𝟙 M.obj.A := rfl

theorem zero_val [Preadditive C] [MonoidalPreadditive C] (M N : LocalModules A) :
    (0 : M ⟶ N).hom.f = 0 := rfl

/-- An intertwining isomorphism lifts to the full subcategory. -/
def isoMk (e : M.obj.A ≅ N.obj.A) (h : M.obj.a ≫ e.hom = e.hom ▷ A ≫ N.obj.a) : M ≅ N :=
  (IsLocalModule A).isoMk (Monad.Algebra.isoMk e h.symm)

/-- The free module on a centralizing object is local. -/
abbrev free (A : C) [MonObj A] [IsCommMonObj A] (X : C) (h : Centralizes X A) :
    LocalModules A :=
  ⟨(rightModuleMonad A).free.obj X, (isLocalModule_free_iff A X).mpr h⟩

end CatLib.LocalModules
