/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:05:24 +08:00
-/
module

public import CatLib.Models.RepS3.BraidedClassification
public import CatLib.FusionCategory.FSymbol.BraidingExt
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.NumberTheory.PrimitiveRootCount

/-! # Actual braidings on a fixed S₃ tensor category

The nontrivial tensor phases admit no braiding. At the trivial tensor
phase, all three solutions are realized and the eigenvalue on the plane
distinguishes the actual structures on the given tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory TensorCategory FSymbol Symbols
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

theorem card_phase : Nat.card Phase = 3 :=
  Complex.natCard_pow_eq 3 one_ne_zero

theorem card_nontrivial : Nat.card {z : Phase // z ≠ trivial} = 2 := by
  let := Nat.finite_of_card_ne_zero (card_phase.trans_ne (by decide))
  let := Fintype.ofFinite Phase
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (· = trivial),
    Fintype.card_subtype_eq,← Nat.card_eq_fintype_card,card_phase]

namespace Marking
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

/-- The R-symbol in the plane channel for a specified braiding. -/
def braidingParameter (b : BraidedCategory C) : Phase := Q.exchangeParameter

theorem braidingParameter_injective : Function.Injective Q.braidingParameter := by
  intro b c h
  have f (d : BraidedCategory C) :
      Q.presentation.basis.crossings d = exchange (Q.braidingParameter d) :=
    Q.presentation.crossings
  apply Q.presentation.basis.crossings_injective Q.presentation.generates
  rw [f,f,h]

/-- Transport a specified exchange phase to a given untwisted category. -/
theorem braidingParameter_surjective (u : Q.parameter = trivial) :
    Function.Surjective Q.braidingParameter := by
  intro r
  have h := (Q.presentation.tensor_iff (BraidedModel.presentation r)).mpr u
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp h
  obtain ⟨b,⟨br⟩⟩ := exists_braidingChoice E.functor
  exact ⟨b,(Q.braided_iff r).mp ⟨{ equiv := E, braided := br, additive := a, linear := l }⟩⟩

def braidings (u : Q.parameter = trivial) : BraidedCategory C ≃ Phase :=
  Equiv.ofBijective Q.braidingParameter
    ⟨Q.braidingParameter_injective,Q.braidingParameter_surjective u⟩

theorem braidable_iff : Nonempty (BraidedCategory C) ↔ Q.parameter = trivial :=
  ⟨fun ⟨_⟩ => Q.untwisted, fun h => ⟨(Q.braidings h).symm trivial⟩⟩

/-- The actual braiding, without dividing by tensor autoequivalences,
is uniquely determined by its braided equivalence class. -/
theorem existsUnique_braiding (u : Q.parameter = trivial) (r : Phase) :
    ∃! b : BraidedCategory C, letI := b; Nonempty (LinearBraidedEquivalence ℂ C (BraidedModel r)) := by
  have h (b : BraidedCategory C) :
      Nonempty (LinearBraidedEquivalence ℂ C (BraidedModel r)) ↔ Q.braidings u b = r :=
    Q.braided_iff r
  exact ⟨_,(h _).mpr ((Q.braidings u).apply_symm_apply r),
    fun b e => (Q.braidings u).eq_symm_apply.mpr ((h b).mp e)⟩

theorem card_braidings :
    Nat.card (BraidedCategory C) = if Q.parameter = trivial then 3 else 0 := by
  split_ifs with u
  · rw [Nat.card_congr (Q.braidings u), card_phase]
  · let := not_nonempty_iff.mp (Q.braidable_iff.not.mpr u)
    exact Nat.card_of_isEmpty

end Marking

theorem tensorModel_braidable_iff (z : Phase) :
    Nonempty (BraidedCategory (TensorModel z)) ↔ z = trivial := by
  rw [(tensorMarking z).braidable_iff,parameter_tensorMarking]

/-- The two other tensor classes cannot occur as the underlying category
of any braided representative. -/
theorem no_braiding {z : Phase} (h : z ≠ trivial) :
    IsEmpty (BraidedCategory (TensorModel z)) :=
  not_nonempty_iff.mp ((tensorModel_braidable_iff z).not.mpr h)

@[simp] theorem braiding_parameter (r : Phase) :
    (tensorMarking trivial).braidingParameter (braiding r) = r :=
  exchangeParameter_braidedMarking r

/-- The explicit matrix braidings exhaust all possibilities on that model. -/
theorem braiding_bijective : Function.Bijective braiding := by
  let Q := tensorMarking trivial
  refine ⟨Function.LeftInverse.injective (g := Q.braidingParameter) braiding_parameter, ?_⟩
  intro b
  exact ⟨_,Q.braidingParameter_injective (braiding_parameter (Q.braidingParameter b))⟩

end CatLib.RepS3
