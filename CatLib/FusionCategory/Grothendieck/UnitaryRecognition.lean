/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:25:21 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryClasses
public import CatLib.FusionCategory.Unitarity.Conjugate

/-! # Recognition of unitary models by intrinsic dimension -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

namespace Realization

/-- Uniqueness of the pseudo-unitary tensor class compares realizations
even when the two object universes and two Hom universes differ. -/
theorem tensor_of_perronCount_one (one : pseudoUnitaryCount h = 1)
    {P : Realization ℂ h} {Q : Realization ℂ h}
    (hp : IsPseudoUnitary P.C) (hq : IsPseudoUnitary Q.C) :
    IsTensorEquivalent ℂ P.C Q.C := by
  let p := resize_equivalent.{1,0} P
  let q := resize_equivalent.{1,0} Q
  let s : Subsingleton (DimensionFiber.{1,0} h (t.globalFPDim : ℂ)) :=
    (Nat.card_eq_one_iff_unique.mp one).1
  let f (R : Realization.{1,0} ℂ h) (u : IsPseudoUnitary R.C) :
      DimensionFiber h (t.globalFPDim : ℂ) :=
    ⟨Quotient.mk _ R,R.pseudoUnitary_iff.mp u⟩
  have e := s.elim (f _ (p.pseudoUnitary_iff.mpr hp)) (f _ (q.pseudoUnitary_iff.mpr hq))
  exact p.symm.trans (((tensorSetoid_iff _ _).mp
    (Quotient.exact (congrArg Subtype.val e))).trans q)

end Realization

namespace UnitaryRealization

theorem of_perronCount_one (Q : UnitaryRealization h) (one : Realization.pseudoUnitaryCount h = 1)
    (P : Realization ℂ h) (p : IsPseudoUnitary P.C) :
    Nonempty (UnitaryModel P.C) :=
  UnitaryModel.of_tensor_equivalence (E := Q.C)
    (Realization.tensor_of_perronCount_one (P := Q.toRealization) (Q := P) one
      (Unitary.pseudoUnitary Q.C) p)

/-- Complex conjugation leaves the norm and the dagger unchanged. -/
def conjugate (Q : UnitaryRealization h) : UnitaryRealization h :=
  @UnitaryRealization.mk _ _ _ _ h (Q.toRealization.conjugate starRingAut)
    (inferInstanceAs (CStarCategory (Unitary.Conjugate Q.C)))
    (inferInstanceAs (UnitaryMonoidalCategory (Unitary.Conjugate Q.C)))

/-- Two inequivalent unitary models exhaust a Perron fiber of size two. -/
theorem of_perronCount_two (Q R : UnitaryRealization.{1,0} h)
    (ne : ¬ IsTensorEquivalent ℂ Q.C R.C) (two : Realization.pseudoUnitaryCount h = 2)
    (P : Realization ℂ h) (p : IsPseudoUnitary P.C) :
    Nonempty (UnitaryModel P.C) := by
  let e := Realization.resize_equivalent.{1,0} P
  let f (S : Realization.{1,0} ℂ h) (u : IsPseudoUnitary S.C) :
      Realization.DimensionFiber h (t.globalFPDim : ℂ) :=
    ⟨Quotient.mk _ S,S.pseudoUnitary_iff.mp u⟩
  let x := f (Realization.resize.{1,0} P) (e.pseudoUnitary_iff.mpr p)
  let y := f Q.toRealization (Unitary.pseudoUnitary Q.C)
  let z := f R.toRealization (Unitary.pseudoUnitary R.C)
  have lift (U : UnitaryRealization.{1,0} h)
      (eq : x = f U.toRealization (Unitary.pseudoUnitary U.C)) :
      Nonempty (UnitaryModel P.C) := by
    have b := (Realization.tensorSetoid_iff _ U.toRealization).mp
      (Quotient.exact (congrArg Subtype.val eq))
    exact UnitaryModel.of_tensor_equivalence (E := U.C) (b.symm.trans e)
  have zy : z ≠ y := fun eq => ne ((Realization.tensorSetoid_iff Q.toRealization
    R.toRealization).mp (Quotient.exact (congrArg Subtype.val eq.symm)))
  by_cases xy : x = y
  · exact lift Q xy
  · exact lift R (((Nat.card_eq_two_iff' y).mp two).unique xy zy)

end UnitaryRealization
end CatLib.FusionTable
