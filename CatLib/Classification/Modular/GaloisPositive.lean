/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:30:19 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisCounts
public import CatLib.Modular.PositiveConjugate

/-! # Positive representatives of simultaneous Galois orbits

The polynomial test on any labeled representative detects whether
the whole orbit contains a positive representative. Its categorical
counterpart uses the same specified ribbon and the same field action.
-/

@[expose] public section
noncomputable section
namespace CatLib.RealizedMatrices
open Polynomial
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The orbit of a labeled matrix pair. -/
def orbit (A : RealizedMatrices n) : GaloisClasses n :=
  Quotient.mk _ (Quotient.mk _ A)

/-- Positivity is imposed on at least one representative, with a
distinguished vacuum throughout. -/
def GaloisClasses.AdmitsPositive (x : GaloisClasses n) : Prop :=
  ∃ A : RealizedMatrices n, A.orbit = x ∧ A.Positive

theorem orbit_eq (A B : RealizedMatrices n) :
    A.orbit = B.orbit ↔
      ∃ (σ : ℂ ≃+* ℂ) (p : Equiv.Perm (Fin n)), p A.vacuum = B.vacuum ∧
        (∀ i j, A.S i j = σ (B.S (p i) (p j))) ∧ ∀ i, A.T i = σ (B.T (p i)) :=
  Quotient.eq.trans (galoisOrbit_mk A B)

theorem orbit_admitsPositive_iff (A : RealizedMatrices n) :
    A.orbit.AdmitsPositive ↔ A.HasPositiveConjugate := by
  constructor
  · rintro ⟨B,h,p⟩
    obtain ⟨σ,i,u,s,t⟩ := (B.orbit_eq A).mp h
    exact ⟨σ,(B.positive_relabel (B := A.conjugate σ) ⟨i,u,s,t⟩).mp p⟩
  · rintro ⟨σ,p⟩
    exact ⟨A.conjugate σ,((A.conjugate σ).orbit_eq A).mpr
      ⟨σ,.refl _,rfl,fun _ _ => rfl,fun _ => rfl⟩,p⟩

theorem orbit_positive_iff_root (A : RealizedMatrices n) :
    A.orbit.AdmitsPositive ↔
      aeval (∑ i, (A.fusionTable.fpDim i : ℂ)) (minpoly ℤ (∑ i, A.S A.vacuum i)) = 0 :=
  A.orbit_admitsPositive_iff.trans A.positive_conjugate_iff_root

end CatLib.RealizedMatrices

namespace CatLib.ModularRankModel
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

/-- The orbit test detects positive conjugates of an actual modular category. -/
theorem matrices_orbit_positive (P : ModularRankModel.{1} n) :
    P.matrices.orbit.AdmitsPositive ↔ P.twist.HasPositiveConjugate :=
  P.matrices.orbit_admitsPositive_iff.trans
    (P.matrices.hasPositiveConjugate_iff P.twist P.numbering
      (P.numbering.apply_symm_apply _) (fun _ _ => rfl))

end CatLib.ModularRankModel
