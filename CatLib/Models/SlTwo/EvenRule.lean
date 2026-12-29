/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:45:50 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenTop
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.FusionChannels.TensorRecognition
public import CatLib.FusionCategory.MugerPrime
public import CatLib.CategoryTheory.Monoidal.InversePairing

/-! # Fusion-theoretic rigidity of the odd-level even sector

The middle label has a square containing every simple, forcing uniqueness
of a pivotal structure. The square of any nonunit contains integral spin
one, which generates every other label. In particular any modular
realization is prime, including when the rank is composite.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ℓ : ℕ}

/-- Integral spin nearest to the middle of the original alcove. -/
def middleSpin (ℓ : ℕ) : Fin (ℓ/2+1) := ⟨(ℓ/2+1)/2,by omega⟩

theorem even_full_square (odd : ℓ % 2 = 1) (i : Fin (ℓ/2+1)) :
    evenTable ℓ (middleSpin ℓ) (middleSpin ℓ) i = 1 := by
  change fusionCoeff ℓ (2*((ℓ/2+1)/2)) (2*((ℓ/2+1)/2)) (2*i.val) = 1
  simp only [fusionCoeff,Nat.even_iff]
  split <;> omega

private theorem spin_one_in_square (odd : ℓ % 2 = 1) (i : Fin (ℓ/2+1)) (hi : i ≠ 0) :
    evenTable ℓ i i ⟨1,by simp only [ne_eq,Fin.ext_iff,Fin.val_zero] at hi; omega⟩ ≠ 0 := by
  simp only [ne_eq,Fin.ext_iff,Fin.val_zero] at hi
  change fusionCoeff ℓ (2*i.val) (2*i.val) (2*1) ≠ 0
  simp only [fusionCoeff,Nat.even_iff]
  split <;> omega

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (odd : ℓ % 2 = 1) (e : Fin (ℓ/2+1) ≃ SimpleClass C)
    (h : categoryTable k e = evenTable ℓ)
include odd h

theorem even_unique_pivot : Subsingleton (PivotalStructure C) := by
  apply subsingleton_pivotal_of_full_square k (e (middleSpin ℓ))
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (show 0 < categoryTable k e (middleSpin ℓ) (middleSpin ℓ) j by rw [h,even_full_square odd]; decide)

omit [IsAlgClosed k] in
theorem even_not_pointed (pos : 3 ≤ ℓ) : ¬ IsPointedTensorCategory (C := C) := by
  intro p
  let X := (e (middleSpin ℓ)).rep
  let : Simple (X ⊗ X) := (p X inferInstance).simple_tensor X
  have eq (i : Fin (ℓ/2+1)) : e i = SimpleClass.of (X ⊗ X) := by
    have a : 0 < Module.finrank k ((e i).rep ⟶ X ⊗ X) :=
      show 0 < categoryTable k e (middleSpin ℓ) (middleSpin ℓ) i by rw [h,even_full_square odd]; decide
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp a
    exact SimpleClass.eq_of_nonzero_to_iso_rep (SimpleClass.repOfIso _).symm f hf
  have ne := e.injective ((eq 0).trans (eq ⟨1,by omega⟩).symm)
  simp [Fin.ext_iff] at ne

theorem even_closed (S : ClosedSimpleClasses k C) :
    S = ClosedSimpleClasses.trivial k ∨ S = ⊤ := by
  have u := ((evenTable_laws ℓ).simple_labels k e h).1
  by_cases none : ∀ i, S.mem (e i) → i = 0
  · left
    apply le_antisymm _ S.trivial_le
    intro y hy
    obtain ⟨i,rfl⟩ := e.surjective y
    exact (congrArg e (none i hy)).trans u
  push Not at none
  obtain ⟨i,hi,ni⟩ := none
  right
  have m := spin_one_in_square odd i ni
  rw [← h] at m
  have one := S.mul _ _ _ hi hi m
  have all (j : ℕ) (hj : j ≤ ℓ/2) : S.mem (e ⟨j,by omega⟩) := by
    induction j with
    | zero => exact u.symm ▸ S.unit
    | succ j ih =>
      apply S.mul _ _ _ one (ih (by omega))
      change categoryTable k e ⟨1,by omega⟩ ⟨j,by omega⟩ ⟨j+1,by omega⟩ ≠ 0
      rw [h]
      change fusionCoeff ℓ (2*1) (2*j) (2*(j+1)) ≠ 0
      simp only [fusionCoeff,Nat.even_iff]
      split <;> omega
  apply top_unique
  intro y _
  obtain ⟨j,rfl⟩ := e.surjective y
  exact all j.val (by omega)

end CatLib.SlTwo
