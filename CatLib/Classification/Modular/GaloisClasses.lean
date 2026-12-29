/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:24:59 +08:00
-/
module

public import CatLib.Modular.MatrixGalois

/-! # Quotients by simultaneous scalar conjugation

Changing the scalar action twice composes the field automorphisms.
The identifications of the resulting categories are the identity on
objects and arrows. These orbit quotients make sense in any rank.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
universe u

/-- Scalar conjugation defines an equivalence relation whenever the
identity and composition laws hold. -/
def GaloisRelated.setoid {X : Type*} (a : (ℂ ≃+* ℂ) → X → X)
    (one : ∀ x, a (RingEquiv.refl _) x = x)
    (mul : ∀ σ τ x, a τ (a σ x) = a (σ.trans τ) x) : Setoid X where
  r := GaloisRelated a
  iseqv := by
    refine ⟨fun x => ⟨RingEquiv.refl _,(one x).symm⟩,?_,?_⟩
    · rintro x y ⟨σ,rfl⟩
      refine ⟨σ.symm,?_⟩
      rw [mul,show σ.trans σ.symm = RingEquiv.refl _ from RingEquiv.ext σ.symm_apply_apply,one]
    · rintro x y z ⟨σ,rfl⟩ ⟨τ,rfl⟩
      exact ⟨τ.trans σ,mul _ _ _⟩

namespace RealizedMatrices

def galoisSetoid (n : ℕ) : Setoid (Classes n) :=
  GaloisRelated.setoid onClasses
    (by rintro x; obtain ⟨A,rfl⟩ := Quotient.exists_rep x; rfl)
    (by rintro σ τ x; obtain ⟨A,rfl⟩ := Quotient.exists_rep x; rfl)

/-- Realizable pairs up to a common field automorphism and simultaneous
relabeling preserving the vacuum. -/
abbrev GaloisClasses (n : ℕ) := Quotient (galoisSetoid n)

end RealizedMatrices

namespace ModularRankModel
variable {n : ℕ}

theorem conjugate_refl (P : ModularRankModel.{u} n) :
    (P.conjugate (RingEquiv.refl ℂ)).twist.EquivalentOver ℂ P.twist := by
  exact ⟨LinearBraidedEquivalence.refl,fun _ => rfl⟩

set_option synthInstance.maxHeartbeats 120000 in
theorem conjugate_trans (P : ModularRankModel.{u} n) (σ τ : ℂ ≃+* ℂ) :
    ((P.conjugate σ).conjugate τ).twist.EquivalentOver ℂ (P.conjugate (σ.trans τ)).twist := by
  exact ⟨LinearBraidedEquivalence.refl,fun _ => rfl⟩

def galoisRibbonSetoid (n : ℕ) : Setoid (Classes.{u} n) :=
  GaloisRelated.setoid onRibbon
    (by
      intro x
      obtain ⟨P,rfl⟩ := Quotient.exists_rep x
      exact Quotient.sound P.conjugate_refl)
    (by
      intro σ τ x
      obtain ⟨P,rfl⟩ := Quotient.exists_rep x
      exact Quotient.sound (P.conjugate_trans σ τ))

abbrev GaloisClasses (n : ℕ) := Quotient (galoisRibbonSetoid.{u} n)

def galoisBraidedSetoid (n : ℕ) : Setoid (BraidedClasses.{u} n) :=
  GaloisRelated.setoid onBraided
    (by
      intro x
      obtain ⟨P,rfl⟩ := Quotient.exists_rep x
      exact Quotient.sound P.conjugate_refl.nonempty)
    (by
      intro σ τ x
      obtain ⟨P,rfl⟩ := Quotient.exists_rep x
      exact Quotient.sound (P.conjugate_trans σ τ).nonempty)

abbrev GaloisBraidedClasses (n : ℕ) := Quotient (galoisBraidedSetoid.{u} n)

end ModularRankModel
end CatLib
