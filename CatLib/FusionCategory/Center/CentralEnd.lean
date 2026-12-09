module

public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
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
  [MonoidalPreadditive C] [IsFusionCategory k C]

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
      F.map a ≫ t = u i ≫ G.map a := by
  apply Semisimple.exists_component_on_simples F G u _ X (IsMultifusionCategory.semisimple (k := k) X)
  intro i j b
  by_cases hb : b = 0
  · simp [hb]
  have : IsIso b := (isIso_iff_nonzero b).mpr hb
  have hi : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso b⟩
  revert b
  rw [hi]
  intro b
  obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id k b
  simp

/-- Arbitrary components on the simple representatives extend uniquely to a natural transformation. -/
def natTransSimpleEquiv : (F ⟶ G) ≃ (∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep) := by
  let extn (u : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep) : F ⟶ G := {
    app X := (exists_component_on_simples k F G u X).choose
    naturality X Y f := by
      apply map_ext_simple k F
      intro i a
      have hx := (exists_component_on_simples k F G u X).choose_spec i a
      have hy := (exists_component_on_simples k F G u Y).choose_spec i (a ≫ f)
      rw [← Category.assoc, ← F.map_comp, hy, G.map_comp, ← Category.assoc, ← hx, Category.assoc] }
  refine ⟨fun η i => η.app i.rep, extn, fun η => ?_, fun u => ?_⟩
  · ext X
    apply map_ext_simple k F
    intro i a
    exact ((exists_component_on_simples k F G (fun i => η.app i.rep) X).choose_spec i a).trans (η.naturality a).symm
  · funext i
    have h := (exists_component_on_simples k F G u i.rep).choose_spec i (𝟙 _)
    rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h
    exact h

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
