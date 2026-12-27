/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:45:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Identity
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CentralizerBimonad
public import CatLib.TensorCategory.Center.Coend.CentralizerOfConjCoend
public import CatLib.TensorCategory.Center.Monad.CentreIso
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict

/-! # The central Hopf monad as the centralizer of the identity

Under the universal-family description the two bracketings of the coend
have the same underlying object. The unit, multiplication and comonoidal
structure agree by uniqueness on the universal family. In particular the
braiding of modules is given by this family followed by the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category CentralMonad Bimonad
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

section
variable [RightRigidCategory C]

/-- From the universal family to the coend with left-associated legs. -/
def asCentralCoend (Q : Centralizer (𝟭 C)) : CategoryTheory.Centralizer C :=
  centralizerOfConjCoend fun V => ConjCoend.ofUniversal (Q V)

@[simp] theorem asCentralCoend_ι (Q : Centralizer (𝟭 C)) (V X : C) :
    (asCentralCoend Q).ι V X = (α_ Xᘁ V X).hom ≫ (Q V).part.coeff X := rfl

/-- The inverse construction returns CatLib's universal family. -/
def ofCentralCoend (Z : CategoryTheory.Centralizer C) : Centralizer (𝟭 C) :=
  fun V => (Z.conjCoend V).toUniversal

@[simp] theorem ofCentralCoend_coeff (Z : CategoryTheory.Centralizer C) (V X : C) :
    (ofCentralCoend Z V).part.coeff X = (α_ Xᘁ V X).inv ≫ Z.ι V X :=
  (tensorLeftHomEquiv (V ⊗ X) X Xᘁ _).symm_apply_apply _

theorem centralizer_iff :
    Nonempty (Centralizer (𝟭 C)) ↔ Nonempty (CategoryTheory.Centralizer C) :=
  ⟨Nonempty.map asCentralCoend, Nonempty.map ofCentralCoend⟩

end

namespace Centralizer
variable (P : HopfDouble.Centralizer (𝟭 C))

section
variable [RightRigidCategory C]

abbrev centralStructure := (asCentralCoend P).centralStructure

theorem bend_eq (X Y : C) :
    bend ((asCentralCoend P).leg X) Y = (P X).part.app Y := by
  unfold bend CategoryTheory.Centralizer.leg
  rw [asCentralCoend_ι, Iso.inv_hom_id_assoc]
  exact Equiv.apply_symm_apply _ _

theorem universal_eq (X Y : C) :
    ((asCentralCoend P).conjCoend X).u Y = (P X).part.app Y := P.bend_eq X Y

theorem central_map {X Y : C} (f : X ⟶ Y) :
    (asCentralCoend P).map f = P.map f := by
  apply P.map_unique
  intro A
  rw [← P.bend_eq, ← P.bend_eq]
  exact (asCentralCoend P).u_map_leg f A

theorem central_unit (X : C) : P.centralStructure.η.app X = P.unit X := by
  rw [CategoryTheory.Centralizer.Structure.η_app, ConjCoend.ι, P.universal_eq]
  change _ = (ρ_ X).inv ≫ (P X).part.app (𝟙_ C) ≫ 𝟙 (𝟙_ C) ▷ (P X).obj ≫ (λ_ _).hom
  erw [id_whiskerRight, id_comp]
  rfl

theorem central_mul (X : C) : P.centralStructure.μ.app X = P.mul X := by
  apply (P (P X).obj).hom_ext
  intro B
  rw [P.mul_spec]
  apply P.tensor_ext X
  intro A
  rw [P.cross, CategoryTheory.Centralizer.Structure.μ_app]
  have h := u_u_mu (asCentralCoend P).conjCoend X A B
  rw [P.universal_eq, P.universal_eq, P.universal_eq] at h
  change _ = (α_ X A B).hom ≫ (P X).part.app (A ⊗ B) ≫
    𝟙 (A ⊗ B) ▷ (P X).obj ≫ (α_ A B (P X).obj).hom
  erw [id_whiskerRight, id_comp]
  exact h

theorem central_delta (X Y : C) :
    P.centralStructure.δ X Y = P.delta (T := Monad.id C) X Y := by
  apply (P (X ⊗ Y)).hom_ext
  intro A
  erw [P.delta_spec (T := Monad.id C)]
  have h := P.centralStructure.u_δ X Y A
  rw [P.bend_eq, P.bend_eq, P.bend_eq] at h
  change _ = (α_ X Y A).hom ≫ X ◁ (P Y).part.app A ≫ (α_ X A (P Y).obj).inv ≫
    (P X).part.app A ▷ (P Y).obj ≫ (α_ A (P X).obj (P Y).obj).hom ≫
      𝟙 A ▷ ((P X).obj ⊗ (P Y).obj)
  rw [id_whiskerRight, comp_id]
  exact h

theorem central_counit :
    P.centralStructure.ε = P.counit (T := Monad.id C) := by
  apply (P (𝟙_ C)).hom_ext
  intro A
  erw [P.counit_spec (T := Monad.id C)]
  have h := P.centralStructure.u_ε A
  rw [P.bend_eq] at h
  change _ = (λ_ A).hom ≫ 𝟙 A ≫ (ρ_ A).inv
  rw [id_comp]
  exact h

/-- The action of a half-braiding by the universal property. -/
def centralAction (M : Center C) : (P M.1).obj ⟶ M.1 :=
  (P M.1).desc { app := fun Y => (M.2.β Y).hom, naturality := fun _ _ f => M.2.naturality f }

omit [RightRigidCategory C] in
@[reassoc] theorem centralAction_spec (M : Center C) (X : C) :
    (P M.1).part.app X ≫ X ◁ P.centralAction M = (M.2.β X).hom :=
  (P M.1).fac _ X

theorem centralAction_eq (M : Center C) :
    (asCentralCoend P).centerAction M = P.centralAction M := by
  rw [CategoryTheory.Centralizer.centerAction_eq]
  apply (P M.1).hom_ext
  intro X
  erw [P.centralAction_spec M, ← P.universal_eq]
  exact u_actionOfBraiding _ M.2 X

end

variable [RigidCategory C]

theorem central_bimonad_eq :
    (⟨P.centralStructure.toMonad, P.centralStructure.isBimonad⟩ :
      Σ T : Monad C, IsBimonad T) = ⟨P.oplaxMonad, P.bimonad (T := Monad.id C)⟩ := by
  apply bundled_ext
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]
    exact P.central_map f
  · exact heq_of_eq (funext P.central_unit)
  · exact heq_of_eq (funext P.central_mul)
  · exact heq_of_eq (funext fun X => funext (P.central_delta X))
  · exact heq_of_eq P.central_counit

theorem central_R (X Y : C) :
    P.centralStructure.rMatrix X Y = (P X).part.app Y ≫ P.unit Y ▷ (P X).obj := by
  rw [CategoryTheory.Centralizer.Structure.rMatrix_eq, P.universal_eq,
    ← P.central_unit, CategoryTheory.Centralizer.Structure.η_app]
  rfl

private def Realizes (U : Σ T : Monad C, IsBimonad T) : Prop :=
  letI := U.2
  Hopf U.1 ∧ ∃ (r : RMatrix U.1) (e : IsoCat (Center C) U.1.Algebra),
    (∀ X Y, HEq (r.R.app X Y) ((P X).part.app Y ≫ P.unit Y ▷ (P X).obj)) ∧
    e.functor ⋙ U.1.forget = Center.forget C ∧
    (∀ M, HEq (e.functor.obj M).a (P.centralAction M)) ∧
    letI := r.braiding
    ∃ _ : e.functor.Braided, StrictMonoidal e.functor

private theorem realizes : P.Realizes ⟨P.oplaxMonad, P.bimonad (T := Monad.id C)⟩ := by
  rw [← P.central_bimonad_eq]
  let s := P.centralStructure
  let e : IsoCat (Center C) s.toMonad.Algebra :=
    ⟨s.toModules, s.toCenter, s.toModules_comp_toCenter.symm, s.toCenter_comp_toModules⟩
  refine ⟨⟨⟨s.leftAntipode⟩, ⟨s.rightAntipode⟩⟩, s.matrix, e,
    fun X Y => heq_of_eq (P.central_R X Y), rfl, ?_, ?_⟩
  · intro M
    exact heq_of_eq (((asCentralCoend P).centerAction_eq M).symm.trans (P.centralAction_eq M))
  · let := s.matrix.braiding
    let h := s.toModulesBraided
    refine ⟨h, ?_⟩
    exact ⟨identity_of_separated (Cross.separated s.toMonad) _ rfl rfl,
      fun _ _ => identity_of_separated (Cross.separated s.toMonad) _ rfl rfl⟩

/-- The two antipodes of the identity centralizer, on CatLib's bimonad. -/
theorem central_hopf :
    letI := P.bimonad (T := Monad.id C)
    Hopf P.oplaxMonad := P.realizes.1

/-- The centre is strictly isomorphic over C to the braided category of algebras.
The formula for each action is independent of choices of duality comparisons. -/
theorem central_quasitriangular :
    letI := P.bimonad (T := Monad.id C)
    ∃ (r : RMatrix P.oplaxMonad) (e : IsoCat (Center C) P.oplaxMonad.Algebra),
      (∀ X Y, r.R.app X Y = (P X).part.app Y ≫ P.unit Y ▷ (P X).obj) ∧
      e.functor ⋙ P.oplaxMonad.forget = Center.forget C ∧
      (∀ M, HEq (e.functor.obj M).a (P.centralAction M)) ∧
      letI := r.braiding
      ∃ _ : e.functor.Braided, StrictMonoidal e.functor := by
  obtain ⟨r, e, h, z⟩ := P.realizes.2
  exact ⟨r, e, fun X Y => eq_of_heq (h X Y), z⟩

end Centralizer
end CatLib.HopfDouble
