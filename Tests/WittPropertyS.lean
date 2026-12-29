/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:46:54 +08:00
-/
import CatLib.FusionCategory.SuperWitt.PropertySImage
import CatLib.FusionCategory.Witt.PointedIsingFibonacci

/-! # Property S relations in ordinary and super-Witt groups -/

noncomputable section
open CatLib CatLib.Witt CatLib.Witt.PropertySProduct
open scoped Classical DirectSum

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Model k}

example (s : X.PropertyS) (t : Y.PropertyS) :
    index s = index t ↔ Nonempty (LinearBraidedEquivalence k X.C Y.C) ∨
      Nonempty (LinearBraidedEquivalence k X.C Y.reverse.C) :=
  index_eq_iff s t

example (s : X.PropertyS) (n : ℕ) (h : 2 ≤ n) :
    IsCompletelyAnisotropic k (X.tensorPower n).C ↔
      ¬ Nonempty (LinearBraidedEquivalence k X.C X.reverse.C) := by
  rw [s.power_anisotropic_iff,or_iff_right (by omega),← s.neg_iff s]

example (s : X.PropertyS) (e : LinearBraidedEquivalence k X.C X.reverse.C) :
    addOrderOf (classOf X) = 2 ∧
      ¬ IsWeaklyGroupTheoreticalFusion k X.C := by
  refine ⟨s.order_two_iff.mpr ⟨e⟩,fun h => s.not_nilpotent ?_⟩
  exact nilpotent_of_anisotropic (X:=X) h s.anisotropic

example (i : Index k) (n : ℤ) :
    (propertySCoordinates k (DirectSum.of (fun j => ZMod (modulus j)) i n)).val =
      n • classOf (generator i) :=
  propertySCoordinates_of k i n

example {L M : List (Model k)} (l : Letters L) (m : Letters M)
    (a b : ↥(pointedSubgroup k ⊔ isingSubgroup k)) :
    classOf (Model.tensorList L) + a.val = classOf (Model.tensorList M) + b.val ↔
      a.val = b.val ∧ ∀ x, signedMultiplicity L x = signedMultiplicity M x ∧
        (x = -x → parityMultiplicity L x = parityMultiplicity M x) :=
  mixed_iff l m a.property b.property

example {L M : List (Model k)} (l : Letters L) (m : Letters M) :
    SuperWitt.baseChange k (classOf (Model.tensorList L)) =
      SuperWitt.baseChange k (classOf (Model.tensorList M)) ↔
      classOf (Model.tensorList L) = classOf (Model.tensorList M) := by
  rw [SuperWitt.propertyS_words_eq_iff l m,equal_iff l m]

example {x : WittGroup k} (h : x ∈ propertySSubgroup k) (Y : Model k)
    (e : classOf Y = x) (w : IsWeaklyGroupTheoreticalFusion k Y.C) : x = 0 :=
  AddSubgroup.disjoint_def.mp propertyS_disjoint_pointed_ising h
    (mem_pointed_ising_iff_weak.mpr ⟨Y,e,w⟩)

example (h : X.IsFibonacciType) (n : ℕ) (hn : n ≠ 0) :
    ¬ IsWeaklyGroupTheoreticalFusion k (X.tensorPower n).C :=
  h.power_not_weak hn

#print axioms CatLib.Witt.Model.PropertyS.power_anisotropic_iff
#print axioms CatLib.Witt.Model.PropertyS.infinite_order_iff
#print axioms CatLib.Witt.PropertySProduct.reduced_form
#print axioms CatLib.Witt.PropertySProduct.mixed_iff
#print axioms CatLib.Witt.propertySCoordinates
#print axioms CatLib.Witt.propertySMixedCoordinates
#print axioms CatLib.Witt.propertyS_mixed_torsion_iff
#print axioms CatLib.Witt.weak_mem_pointed_ising_over
#print axioms CatLib.Witt.anisotropic_nilpotent_iff
#print axioms CatLib.SuperWitt.pointedPropertySImageCoordinates
#print axioms CatLib.SuperWitt.propertyS_words_eq_iff
