/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:19:34 +08:00
-/
import CatLib.FusionCategory.Witt.IsingProducts

/-! # Ising representatives, products and complete condensations -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt CatLib.Witt.IsingProduct
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

example {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (d : fusionGlobalFPDim (C:=C) k = 4) (np : ¬ IsPointedTensorCategory (C:=C)) :
    ∃! z, Nonempty (LinearBraidedEquivalence k C (isingModelOver k z).C) :=
  unique_ising_form k d np

example : Nat.card (Quotient (modelEquivalence (fun X : Model k => X.IsIsingType))) = 8 :=
  card_ising_braided k

example (X : Model k) (h : X.IsIsingType) :
    IsCompletelyAnisotropic k X.C ∧ addOrderOf (classOf X) = 16 ∧
    Nat.card (SimpleClass X.C) = 3 ∧ classOf X ∉ pointedSubgroup k :=
  ⟨h.anisotropic,h.order,h.rank,h.not_pointed_class⟩

example (x : WittGroup k) :
    x ∈ isingSubgroup k ↔ ∃ X : Model k, classOf X = x ∧ fusionGlobalFPDim (C:=X.C) k = 4 :=
  ising_iff_dimension_four

example (x : WittGroup k) :
    HasRepresentative x 3 4 ↔ x ∈ isingSubgroup k ∧ x ∉ pointedSubgroup k :=
  ising_representative_iff k x

example (x : WittGroup k) :
    Signature.Pointed.Presents x 4 ↔ x ∈ isingSubgroup k ∧ x ∈ pointedSubgroup k :=
  pointed_four_iff

example (x : WittGroup k) (h : x ∈ isingSubgroup k) (z : x ≠ 0)
    (X : Model k) (e : classOf X = x) :
    4 ≤ fusionGlobalFPDim (C:=X.C) k :=
  ising_minimal_dimension (X:=X) (e.symm ▸ h) (e.trans_ne z)

example (n : ℤ) (h : Odd n) :
    classOf (isingModelOver k (Ising.indexed n h)) +
      classOf (isingModelOver k (Ising.indexed (-n) h.neg)) = 0 := by
  rw [ising_indexed_class k n h,ising_indexed_class k (-n) h.neg,neg_smul,add_neg_cancel]

example {L M : List (Model k)} (l : Letters L) (m : Letters M) :
    classOf (Model.tensorList L) = classOf (Model.tensorList M) ↔
      (l.charges.map Ising.Charge.wittIndex).sum = (m.charges.map Ising.Charge.wittIndex).sum :=
  l.equal_iff m

example {L : List (Model k)} (l : Letters L) :
    (IsCompletelyAnisotropic k (Model.tensorList L).C ↔ L.length ≤ 1) ∧
    (classOf (Model.tensorList L) ∈ pointedSubgroup k ↔ Even L.length) ∧
    ((∃! z, classOf (isingModelOver k z) = classOf (Model.tensorList L)) ↔ Odd L.length) :=
  ⟨l.anisotropic_iff,l.pointed_iff,l.ising_iff⟩

example {L : List (Model k)} (l : Letters L) (X : Model k)
    (r : Reduces (Model.tensorList L) X) (a : IsCompletelyAnisotropic k X.C) :
    Nat.card (SimpleClass X.C) = if (l.charges.map Ising.Charge.wittIndex).sum = 0 then 1
      else if Even L.length then 4 else 3 :=
  l.reduction_rank r a

#print axioms CatLib.Witt.unique_ising_form
#print axioms CatLib.Witt.card_ising_braided
#print axioms CatLib.Witt.ising_iff_dimension_four
#print axioms CatLib.Witt.ising_minimal_dimension
#print axioms CatLib.Witt.IsingProduct.Letters.anisotropic_iff
#print axioms CatLib.Witt.IsingProduct.Letters.equal_iff
#print axioms CatLib.Witt.IsingProduct.Letters.reduction_rank
