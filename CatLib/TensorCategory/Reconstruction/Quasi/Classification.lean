/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:45:47 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Gauge
public import CatLib.TensorCategory.Reconstruction.Quasi.Pairs
public import CatLib.TensorCategory.Reconstruction.Quasi.Invariance
public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery

/-! # Reconstruction up to twist (EGNO Theorem 5.12.7) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

universe w
variable {k : Type w} [Field k]

namespace FiniteQuasiBialgebra

theorem representations_congr {A B : FiniteQuasiBialgebra k} (h : A ≈ B) :
    A.representations ≈ B.representations := by
  change Relation.EqvGen gauge A B at h
  induction h with
  | rel A B h =>
    obtain ⟨e⟩ := h
    let := A.Q.monoidalCategory
    let := B.Q.monoidalCategory
    exact e.quasiFiberEquivalent.symm
  | refl => exact Setoid.refl _
  | symm _ _ _ ih => exact Setoid.symm ih
  | trans _ _ _ _ _ ih ij => exact Setoid.trans ih ij

/-- The regular action recovers each of the three structure maps. -/
theorem endQuasiBialgebra_representations (A : FiniteQuasiBialgebra k) :
    A.representations.endQuasiBialgebra ≈ A :=
  Setoid.symm (Relation.EqvGen.rel _ _ (show gauge A A.representations.endQuasiBialgebra from
    ⟨A.Q.recover⟩))

end FiniteQuasiBialgebra

namespace QuasiFiberPair

theorem endQuasiBialgebra_congr {P Q : QuasiFiberPair k} (h : P ≈ Q) :
    P.endQuasiBialgebra ≈ Q.endQuasiBialgebra :=
  Relation.EqvGen.rel _ _ (FiberEnd.gaugeEquiv_of_quasiFiberEquivalent Q.J P.J
    Q.normalized P.normalized (Setoid.symm h))

/-- EGNO (5.26). Taking the endomorphism quasi-bialgebra and taking the
representation category with its forgetful functor are inverse on classes. -/
def classification (k : Type w) [Field k] : Classes k ≃ FiniteQuasiBialgebra.Classes k where
  toFun := Quotient.map endQuasiBialgebra (fun _ _ => endQuasiBialgebra_congr)
  invFun := Quotient.map FiniteQuasiBialgebra.representations
    (fun _ _ => FiniteQuasiBialgebra.representations_congr)
  left_inv := Quotient.ind fun P => Quotient.sound P.representations_endQuasiBialgebra
  right_inv := Quotient.ind fun A => Quotient.sound A.endQuasiBialgebra_representations

@[simp] theorem classification_mk (P : QuasiFiberPair k) :
    classification k ⟦P⟧ = ⟦P.endQuasiBialgebra⟧ := rfl

@[simp] theorem classification_symm_mk (A : FiniteQuasiBialgebra k) :
    (classification k).symm ⟦A⟧ = ⟦A.representations⟧ := rfl

end QuasiFiberPair
end CatLib
