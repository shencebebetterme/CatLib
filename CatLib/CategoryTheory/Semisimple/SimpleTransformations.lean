/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:01:42 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.AdditiveExtension
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Extending transformations from simple objects

For additive functors out of a semisimple category, compatible components
on simple representatives extend to a unique natural transformation. The
compatibility on each division algebra of simple endomorphisms allows
arbitrary ground fields.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]

open CategoryTheory.Semisimple (IsRetractOfFiniteSum)

/-- Finite semisimplicity presents each object as a sum of simple representatives. -/
theorem _root_.CatLib.IsFiniteSemisimple.isRetractOfFiniteSum {X : C} (ss : IsFiniteSemisimple X) :
    IsRetractOfFiniteSum (@SimpleClass.rep C _ _) X := by
  obtain ⟨_, v, ⟨e⟩⟩ := ss.exists_rep_decomposition
  exact IsRetractOfFiniteSum.of_iso v e

/-- A map from `F(X)` is determined on the simple summands of `X`.
Only the source needs to have biproducts. -/
theorem map_ext_simple {X : C} {Y : D} {f g : F.obj X ⟶ Y}
    (ss : IsFiniteSemisimple X)
    (h : ∀ (i : SimpleClass C) (a : i.rep ⟶ X), F.map a ≫ f = F.map a ≫ g) : f = g :=
  ss.isRetractOfFiniteSum.map_ext F h

/-- To test naturality on simples it suffices to test endomorphisms of each
representative separately. -/
theorem natural_on_simples_of_endomorphisms
    (u : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep)
    (h : ∀ (i : SimpleClass C) (f : i.rep ⟶ i.rep), F.map f ≫ u i = u i ≫ G.map f)
    (i j : SimpleClass C) (f : i.rep ⟶ j.rep) : F.map f ≫ u j = u i ≫ G.map f := by
  by_cases z : f = 0
  · simp [z]
  let := isIso_of_hom_simple z
  have e : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
  subst j
  exact h i f

omit [F.Additive] in
/-- Compatible component maps on simples extend across a decomposition of `X`. -/
theorem exists_component_on_simples (u : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep)
    (natural : ∀ i j (f : i.rep ⟶ j.rep), F.map f ≫ u j = u i ≫ G.map f)
    (X : C) (ss : IsFiniteSemisimple X) :
    ∃ t : F.obj X ⟶ G.obj X, ∀ (i : SimpleClass C) (a : i.rep ⟶ X),
      F.map a ≫ t = u i ≫ G.map a :=
  IsRetractOfFiniteSum.exists_component F G u natural ss.isRetractOfFiniteSum

variable (ss : ∀ X : C, IsFiniteSemisimple X)
  (u : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep)
  (natural : ∀ i j (f : i.rep ⟶ j.rep), F.map f ≫ u j = u i ≫ G.map f)

/-- Extend `u_i : F(S_i) → G(S_i)` across finite sums of simples. -/
def extend : F ⟶ G :=
  IsRetractOfFiniteSum.extend F G (fun X => (ss X).isRetractOfFiniteSum) u natural

/-- The extension has the prescribed value at each chosen simple representative. -/
theorem extend_rep (i : SimpleClass C) : (extend F G ss u natural).app i.rep = u i :=
  IsRetractOfFiniteSum.extend_app F G (fun X => (ss X).isRetractOfFiniteSum) u natural i

end CatLib.Semisimple
