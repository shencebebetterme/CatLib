/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:43:39 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Etale
public import CatLib.Classification.Modular.Pointed.ThreeWitt

/-! # Pointed Witt classes fixed by reversing the braiding

The three nonzero involutions in the low-rank pointed list are the
three-fermion plane and the two lines of order five. The two pointed
rows with a proper condensation both represent zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed
open CategoryTheory Witt Signature.Pointed WZW.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Label

/-- The metric Klein group on which each nonunit has spin minus one. -/
def threeFermion : Label := ⟨.kleinFour,1⟩

private theorem four_fixed (a : Label) (h : a.rank = 4) :
    a.witt.val = -a.witt.val ↔ a.etaleCount ≠ 1 ∨ a.rank = 5 ∨ a = threeFermion := by
  rw [four_class h,← add_eq_zero_iff_eq_neg,← two_smul ℕ,← mul_smul,
    ← addOrderOf_dvd_iff_nsmul_eq_zero,Fermionic.ising_order]
  exact (show ∀ b : Label, b.rank = 4 → (16 ∣ 2 * (2 * b.fourIndex) ↔
    b.etaleCount ≠ 1 ∨ b.rank = 5 ∨ b = threeFermion) by decide +kernel) a h

theorem self_inverse_iff (a : Label) :
    a.witt.val = -a.witt.val ↔ a.etaleCount ≠ 1 ∨ a.rank = 5 ∨ a = threeFermion := by
  rcases a with ⟨s,i⟩
  cases s
  · have u : ∀ j : Fin 2, addOrderOf (Label.witt ⟨.cyclicTwo,j⟩).val = 8 := by
      intro j
      fin_cases j
      · change addOrderOf (Label.witt ⟨.cyclicTwo,0⟩).val = 8
        rw [semion,semion_order]
      · change addOrderOf (Label.witt ⟨.cyclicTwo,1⟩).val = 8
        rw [reverse_semion,AddSubgroup.coe_neg,addOrderOf_neg,semion_order]
    rw [← add_eq_zero_iff_eq_neg,← two_smul ℕ,← addOrderOf_dvd_iff_nsmul_eq_zero,u]
    revert i
    decide
  · exact iff_of_false (Three.value_ne_neg i) (by revert i; decide)
  · exact four_fixed _ rfl
  · exact four_fixed _ rfl
  · let p : Nat.Primes := ⟨5,by decide⟩
    have d : 2 • (primeLine p).val = 0 := primeLine_double_one p (by decide)
    refine iff_of_true ?_ (.inr (.inl rfl))
    rw [← add_eq_zero_iff_eq_neg,← two_smul ℕ]
    fin_cases i
    · change 2 • (Label.witt ⟨.cyclicFive,0⟩).val = 0
      rw [cyclicFive_zero,AddSubgroup.coe_add,smul_add,d,zero_add]
      exact (addOrderOf_eq_prime_iff.mp (primary_order p)).1
    · change 2 • (Label.witt ⟨.cyclicFive,1⟩).val = 0
      rw [cyclicFive_one,d]

end Label

/-- Anisotropic rows with a nonzero self-inverse Witt class. -/
abbrev Involution := {a : Label // a.rank = 5 ∨ a = Label.threeFermion}

namespace Involution

theorem card : Fintype.card Involution = 3 := by decide +kernel

abbrev value (x : Involution) := x.val.witt.val

theorem anisotropic (x : Involution) : IsCompletelyAnisotropic ℂ x.val.Model :=
  (x.val.anisotropic_iff LinearBraidedEquivalence.refl).mpr
    ((show ∀ a : Involution, a.val.etaleCount = 1 by decide +kernel) x)

theorem self_inverse (x : Involution) : x.value = -x.value :=
  x.val.self_inverse_iff.mpr (.inr x.property)

theorem value_injective : Function.Injective value := by
  intro a b e
  exact Subtype.ext ((a.val.braided_iff_eq b.val).mp
    (anisotropic_unique (X := a.val.wittModel) (Y := b.val.wittModel) e
      a.anisotropic b.anisotropic))

end Involution
end CatLib.LowRankPointed
