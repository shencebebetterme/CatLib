/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:10:51 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenRibbon
public import CatLib.Classification.Invariant
public import CatLib.Classification.Modular.RankClasses
public import CatLib.NumberTheory.PrimitiveRootPairs
import CatLib.NumberTheory.ReciprocalPair

/-! # Classification of the odd-level adjoint forms up to linear equivalence

The oriented parameter classifies braided and ribbon categories. Forgetting
the braiding identifies exactly the inverse pair of parameters. These are
quotients of actual category realizations, forgetting any chosen numbering.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory Tadpole SU2 FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)

abbrev evenLoop (P : Realization.{1,0,0} ℂ (evenTable_laws ℓ)) : ℂ :=
  (Alcove.ofTable odd P.labels P.table_eq).loop

theorem evenLoop_eq (P : BraidedRealization.{1,0,0} ℂ (evenTable_laws ℓ)) :
    evenLoop odd P.toRealization = -evenBraidParameter odd pos P - (evenBraidParameter odd pos P)⁻¹ :=
  (Alcove.ofTable odd P.labels P.table_eq).loop_parameter (by omega)

include pos in
theorem even_tensor_classes :
    ClassifiedBy (Realization.tensorSetoid.{1,0,0} ℂ (evenTable_laws ℓ))
      (evenLoop odd) (fun t => ∃ z : ℂ, IsPrimitiveRoot z (ℓ+2) ∧ t = -z - z⁻¹) where
  exists_iff t := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨σ,p⟩ := evenModel_realizes odd pos hz
      exact ⟨(evenModel ℓ σ).toRealization,
        (evenLoop_eq odd pos (evenModel ℓ σ).toBraidedRealization).trans (by rw [p])⟩
    · rintro ⟨P,rfl⟩
      rw [show ℓ+2 = 2*(ℓ/2)+3 by omega]
      exact (Alcove.ofTable odd P.labels P.table_eq).parameter
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans
    (even_tensor_iff odd P.labels Q.labels P.table_eq Q.table_eq)

theorem even_braided_classes :
    ClassifiedBy (BraidedRealization.braidedSetoid.{1,0,0} ℂ (evenTable_laws ℓ))
      (evenBraidParameter odd pos) (fun z => IsPrimitiveRoot z (ℓ+2)) where
  exists_iff z := by
    constructor
    · intro hz
      obtain ⟨σ,p⟩ := evenModel_realizes odd pos hz
      exact ⟨(evenModel ℓ σ).toBraidedRealization,p⟩
    · rintro ⟨P,rfl⟩
      exact evenBraidParameter_primitive odd pos P
  equiv_iff P Q := (BraidedRealization.braidedSetoid_iff P Q).trans
    (even_braided_iff odd pos P.labels Q.labels P.table_eq Q.table_eq)

theorem even_ribbon_classes :
    ClassifiedBy (RibbonRealization.ribbonSetoid.{1,0,0} ℂ (evenTable_laws ℓ))
      (fun P => evenBraidParameter odd pos P.toBraidedRealization)
      (fun z => IsPrimitiveRoot z (ℓ+2)) where
  exists_iff z := by
    constructor
    · intro hz
      obtain ⟨σ,p⟩ := evenModel_realizes odd pos hz
      exact ⟨evenModel ℓ σ,p⟩
    · rintro ⟨P,rfl⟩
      exact evenBraidParameter_primitive odd pos P.toBraidedRealization
  equiv_iff P Q := (RibbonRealization.ribbonSetoid_iff P Q).trans
    (even_ribbon_iff odd pos P.labels Q.labels P.table_eq Q.table_eq P.ribbon Q.ribbon)

private theorem loop_eq_iff {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    -z - z⁻¹ = -w - w⁻¹ ↔ z = w ∨ z = w⁻¹ := by
  rw [← add_inv_eq_add_inv_iff hz hw]
  simp only [sub_eq_add_neg,← neg_add,neg_inj]

/-- The forgetful map to tensor equivalence identifies exactly a pair of
opposite orientations. -/
theorem even_forget_iff (P Q : BraidedRealization.{1,0,0} ℂ (evenTable_laws ℓ)) :
    TensorCategory.IsTensorEquivalent ℂ P.C Q.C ↔
      evenBraidParameter odd pos P = evenBraidParameter odd pos Q ∨
      evenBraidParameter odd pos P = (evenBraidParameter odd pos Q)⁻¹ := by
  rw [← Realization.tensorSetoid_iff P.toRealization Q.toRealization,
    (even_tensor_classes odd pos).equiv_iff,evenLoop_eq odd pos P,evenLoop_eq odd pos Q]
  exact loop_eq_iff ((evenBraidParameter_primitive odd pos P).ne_zero (by omega))
    ((evenBraidParameter_primitive odd pos Q).ne_zero (by omega))

include odd pos

theorem even_tensor_count :
    Nat.card (Quotient (Realization.tensorSetoid.{1,0,0} ℂ (evenTable_laws ℓ))) =
      (ℓ+2).totient / 2 :=
  (Nat.card_congr (even_tensor_classes odd pos).classesEquiv).trans (Complex.natCard_primitivePairs
    (by omega) (fun z => -z - z⁻¹)
    (fun _ _ h g => loop_eq_iff (h.ne_zero (by omega)) (g.ne_zero (by omega))))

theorem even_braided_count :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ (evenTable_laws ℓ))) =
      (ℓ+2).totient :=
  (Nat.card_congr (even_braided_classes odd pos).classesEquiv).trans
    (Complex.natCard_isPrimitiveRoot _)

theorem even_ribbon_count :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ (evenTable_laws ℓ))) =
      (ℓ+2).totient :=
  (Nat.card_congr (even_ribbon_classes odd pos).classesEquiv).trans
    (Complex.natCard_isPrimitiveRoot _)

theorem even_nondegenerate_count :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} (evenTable_laws ℓ))) =
      (ℓ+2).totient :=
  (Nat.card_congr (BraidedRealization.nondegenerateClassesEquiv _
    (fun P => even_nondegenerate odd pos P.labels P.table_eq))).trans (even_braided_count odd pos)

theorem even_modular_count :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} (evenTable_laws ℓ))) =
      (ℓ+2).totient :=
  (Nat.card_congr (RibbonRealization.modularClassesEquiv _
    (fun P => (even_isPrimeModular odd pos P.labels P.table_eq P.ribbon).1))).trans
      (even_ribbon_count odd pos)

end CatLib.SlTwo
