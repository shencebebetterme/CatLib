/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:12:45 +08:00
-/
module

public import CatLib.QuantumTopology.AlgebraBraiding
public import CatLib.QuantumTopology.CentralStructure
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict

/-! # The quasitriangular Hopf monad of the central coend

R635–637 for the existing centralizer of the identity. The R-matrix
is the universal family followed by the unit, and the comparison is a
strict braided isomorphism over the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Centralizer
open CategoryTheory MonoidalCategory Category CentralMonad Bimonad
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
variable (P : HopfDouble.Centralizer (𝟭 C))

theorem central_bimonad_eq :
    letI := P.centralStructure.isBimonad
    (⟨P.centralStructure.toMonad, ofOplax P.centralStructure.toMonad⟩ :
      Σ T : Monad C, IsBimonad T) = ⟨P.oplaxMonad, P.bimonad (T := Monad.id C)⟩ := by
  let := P.centralStructure.isBimonad
  apply bundled_ext
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]
    exact P.central_map f
  · exact heq_of_eq (funext P.central_unit)
  · exact heq_of_eq (funext P.central_mul)
  · exact heq_of_eq (funext fun X => funext (P.central_delta X))
  · exact heq_of_eq P.central_counit

/-- The action of a half-braiding by the universal property. -/
def centralAction (M : Center C) : (P M.1).obj ⟶ M.1 :=
  (P M.1).desc { app := fun Y => (M.2.β Y).hom, naturality := fun _ _ f => M.2.naturality f }

omit [RigidCategory C] in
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
  let := s.isHopfMonad
  let R : Exchange s.toMonad := ⟨s.rMatrix, s.isRMatrix.natural⟩
  let e : IsoCat (Center C) s.toMonad.Algebra :=
    ⟨s.toModules, s.toCenter, s.toModules_comp_toCenter.symm, s.toCenter_comp_toModules⟩
  let := ofOplax s.toMonad
  refine ⟨hopf_ofOplax s.toMonad, matrixOfModules s.modulesBraiding, e, ?_, rfl, ?_, ?_⟩
  · intro X Y
    have h := matrixOfModules_R s.modulesBraiding R (fun _ _ => rfl)
    exact heq_of_eq ((congrArg (fun t => t.app X Y) h).trans (P.central_R X Y))
  · intro M
    exact heq_of_eq (((asCentralCoend P).centerAction_eq M).symm.trans (P.centralAction_eq M))
  · apply matrixOfModules_strict s.modulesBraiding s.toModules
    let := Monad.Algebra.monoidalCategory (T := s.toMonad)
    let := s.modulesBraiding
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

end CatLib.HopfDouble.Centralizer
