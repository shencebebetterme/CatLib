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

/-- A family of mutually inequivalent models with the right cardinality
represents each pseudo-unitary class once. The input category can live
in different object and morphism universes from the models. -/
theorem pseudoUnitary_iff_models {I : Type*} (U : I → UnitaryRealization.{1,0} h)
    (distinct : ∀ i j, IsTensorEquivalent ℂ (U i).C (U j).C → i = j)
    (card : Realization.pseudoUnitaryCount h = Nat.card I) (P : Realization ℂ h) :
    IsPseudoUnitary P.C ↔ ∃! i, IsTensorEquivalent ℂ (U i).C P.C := by
  constructor
  · intro p
    let := Realization.finite_tensor.{1,0} ℂ h
    let e := Realization.resize_equivalent.{1,0} P
    let f (S : Realization.{1,0} ℂ h) (u : IsPseudoUnitary S.C) :
        Realization.DimensionFiber h (t.globalFPDim : ℂ) :=
      ⟨Quotient.mk _ S,S.pseudoUnitary_iff.mp u⟩
    let g := fun i => f (U i).toRealization (Unitary.pseudoUnitary _)
    have b : Function.Bijective g := by
      apply (Nat.bijective_iff_injective_and_card g).mpr
      refine ⟨fun i j eq => distinct i j ?_,card.symm⟩
      exact (Realization.tensorSetoid_iff (U i).toRealization (U j).toRealization).mp
        (Quotient.exact (congrArg Subtype.val eq))
    obtain ⟨i,hi⟩ := b.surjective (f (Realization.resize.{1,0} P) (e.pseudoUnitary_iff.mpr p))
    have u := (Realization.tensorSetoid_iff (U i).toRealization (Realization.resize.{1,0} P)).mp
      (Quotient.exact (congrArg Subtype.val hi))
    exact ⟨i,u.trans e,fun j v => distinct j i (v.trans (u.trans e).symm)⟩
  · rintro ⟨i,t,_⟩
    exact t.pseudoUnitary_iff.mp (Unitary.pseudoUnitary _)

def pair (Q R : UnitaryRealization.{1,0} h) : Bool → UnitaryRealization.{1,0} h
  | false => Q
  | true => R

theorem pseudoUnitary_iff_pair (Q R : UnitaryRealization.{1,0} h)
    (ne : ¬ IsTensorEquivalent ℂ Q.C R.C) (two : Realization.pseudoUnitaryCount h = 2)
    (P : Realization ℂ h) :
    IsPseudoUnitary P.C ↔ ∃! i, IsTensorEquivalent ℂ (pair Q R i).C P.C := by
  refine pseudoUnitary_iff_models (pair Q R) ?_ (by simp [two]) P
  rintro (_|_) (_|_) t
  · rfl
  · exact (ne t).elim
  · exact (ne t.symm).elim
  · rfl

/-- Two inequivalent unitary models exhaust a Perron fiber of size two. -/
theorem of_perronCount_two (Q R : UnitaryRealization.{1,0} h)
    (ne : ¬ IsTensorEquivalent ℂ Q.C R.C) (two : Realization.pseudoUnitaryCount h = 2)
    (P : Realization ℂ h) (p : IsPseudoUnitary P.C) :
    Nonempty (UnitaryModel P.C) := by
  obtain ⟨_,e,_⟩ := (pseudoUnitary_iff_pair Q R ne two P).mp p
  exact UnitaryModel.of_tensor_equivalence e

theorem pseudoUnitaryCount_pos (U : UnitaryRealization.{1,0} h) :
    0 < Realization.pseudoUnitaryCount h :=
  Realization.pseudoUnitaryCount_pos U.toRealization ⟨AlgEquiv.refl,
    (Realization.pseudoUnitary_conjugate_iff U.toRealization _).mpr
      (U.toRealization.pseudoUnitary_iff.mp (Unitary.pseudoUnitary U.C))⟩

end UnitaryRealization
end CatLib.FusionTable
