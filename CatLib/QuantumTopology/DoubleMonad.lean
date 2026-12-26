/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:16:33 +08:00
-/
module

public import CatLib.QuantumTopology.CentralMonad
public import CatLib.QuantumTopology.InductionMonad
public import CatLib.QuantumTopology.DrinfeldDouble
public import CatLib.HopfAlgebra.DrinfeldDoubleInclusion.Theorems

/-! # The central monad is induction to the Drinfeld double

R638 on CatLib's identity centralizer. With left modules and the given
order of the double, the comparison belongs on the monoidal opposite.
The comparison preserves both the R-matrices and the individual actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory MonoidalCategory MonoidalOpposite Hopf Hopf.DrinfeldDouble
open HopfDouble Bimonad
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The tensor order for the right centre. -/
@[instance_reducible] def oppositeRigid : RigidCategory (FDRep k H)ᴹᵒᵖ :=
  letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
  letI := MonoidalOpposite.rightRigidCategory (FDRep k H)
  letI := CatLib.TensorCategory.leftRigidCategoryMop (FDRep k H)
  {}

theorem induction_hopf :
    letI := FDRep.rigidCategory (k := k) (A := H)
    letI := InductionMonad.bimonad (inrBialgHom k H)
    Bimonad.Hopf (doubleMonad k H) := by
  let := FDRep.rigidCategory (k := k) (A := H)
  exact InductionMonad.hopf (inrBialgHom k H)

theorem exists_identityCentralizer :
    Nonempty (HopfDouble.Centralizer (𝟭 (FDRep k H)ᴹᵒᵖ)) := by
  let := oppositeRigid k H
  exact centralizer_iff.mpr (DoubleCenter.nonempty_centralizer k H)

attribute [local instance] oppositeRigid

variable (P : HopfDouble.Centralizer (𝟭 (FDRep k H)ᴹᵒᵖ))

/-- The exchange in the order of the monoidal opposite. -/
def oppositeExchange (X Y : (FDRep k H)ᴹᵒᵖ) :
    X ⊗ Y ⟶ (doubleMonad k H).mop.obj Y ⊗ (doubleMonad k H).mop.obj X :=
  letI := InductionMonad.bimonad (inrBialgHom k H)
  ((InductionMonad.matrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)).R.app
    Y.unmop X.unmop).mop

theorem oppositeExchange_eq (X Y : (FDRep k H)ᴹᵒᵖ) :
    oppositeExchange k H X Y =
      (FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)
        Y.unmop X.unmop).mop :=
  congrArg (fun f : Y.unmop ⊗ X.unmop ⟶ (doubleMonad k H).obj X.unmop ⊗
    (doubleMonad k H).obj Y.unmop => f.mop)
    (InductionMonad.matrix_app (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H) _ _)

private def Compares (U : Σ T : Monad (FDRep k H)ᴹᵒᵖ, IsBimonad T) : Prop :=
  letI := U.2
  ∃ (e : U.1 ≅ (doubleMonad k H).mop)
      (R : ∀ X Y, X ⊗ Y ⟶ U.1.obj Y ⊗ U.1.obj X),
    HEq R (fun X Y => (P X).part.app Y ≫ P.unit Y ▷ (P X).obj) ∧
    Monad.IsQuasitriangularHom e.hom R (oppositeExchange k H) ∧
    ∀ M : FDRep k (DrinfeldDouble k H),
      HEq (e.hom.app (mop (DoubleCenter.restrictObj M)) ≫
        ((InductionMonad.comparison (inrBialgHom k H)).functor.obj M).a.mop)
        (P.centralAction ⟨_, DoubleCenter.rightHalfBraiding M⟩)

private theorem compares : Compares k H P ⟨P.oplaxMonad, P.bimonad (T := Monad.id _)⟩ := by
  rw [← P.central_bimonad_eq]
  obtain ⟨e, h, hR, ha⟩ := DoubleCenter.exists_iso_inductionMonad P.centralStructure
  refine ⟨e, P.centralStructure.rMatrix, heq_of_eq (funext fun X => funext (P.central_R X)),
    ⟨h, fun X Y => (hR X Y).trans (oppositeExchange_eq k H X Y).symm⟩, fun M => ?_⟩
  exact heq_of_eq ((ha M).trans (P.centralAction_eq _))

/-- The central bimonad is the opposite induction monad, including the
R-matrix and the action recovered from every representation of the double. -/
theorem central_iso_induction :
    letI := P.bimonad (T := Monad.id _)
    ∃ e : P.oplaxMonad ≅ (doubleMonad k H).mop,
      Monad.IsQuasitriangularHom e.hom
        (fun X Y => (P X).part.app Y ≫ P.unit Y ▷ (P X).obj) (oppositeExchange k H) ∧
      ∀ M : FDRep k (DrinfeldDouble k H),
        e.hom.app (mop (DoubleCenter.restrictObj M)) ≫
          ((InductionMonad.comparison (inrBialgHom k H)).functor.obj M).a.mop =
        P.centralAction ⟨_, DoubleCenter.rightHalfBraiding M⟩ := by
  obtain ⟨e, R, hr, h, ha⟩ := compares k H P
  have he : R = (fun X Y => (P X).part.app Y ≫ P.unit Y ▷ (P X).obj) := eq_of_heq hr
  subst R
  exact ⟨e, h, fun M => eq_of_heq (ha M)⟩

end CatLib.QuantumDouble
