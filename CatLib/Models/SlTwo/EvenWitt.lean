/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:53:21 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenEtale
public import CatLib.Models.SlTwo.EvenChoices
public import CatLib.FusionCategory.Witt.PrimitiveFamily

/-! # Witt generators of the odd-level adjoint SU(2) categories

For each odd level at least three the primitive braid parameters are
distinct Witt classes. Passing from a parameter to its reciprocal gives
the inverse. Thus the subgroup they generate is free abelian of rank
φ(ℓ + 2)/2, with no primality condition on the shifted level.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory FusionTable Witt TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)

section Criterion
variable {X Y : Witt.Model ℂ} (e : Fin (ℓ/2+1) ≃ SimpleClass X.C)
    (h : categoryTable ℂ e = evenTable ℓ) (f : Fin (ℓ/2+1) ≃ SimpleClass Y.C)
    (g : categoryTable ℂ f = evenTable ℓ)
include odd pos h

theorem even_propertyS : X.PropertyS :=
  ⟨even_closed odd e h,even_not_pointed odd e h pos,even_anisotropic odd pos e h⟩

include g

theorem even_witt_eq_iff :
    classOf X = classOf Y ↔
      evenOrientation odd pos e h inferInstance = evenOrientation odd pos f g inferInstance := by
  rw [(even_propertyS odd pos e h).eq_iff (even_propertyS odd pos f g),
    ← isBraidedEquivalent_iff_nonempty]
  exact evenOrientation_iff odd pos e h f g

theorem even_witt_neg_iff :
    classOf X = -classOf Y ↔
      evenOrientation odd pos e h inferInstance = (evenOrientation odd pos f g inferInstance)⁻¹ := by
  rw [← reverse_class,even_witt_eq_iff (Y:=Y.reverse) odd pos e h f g]
  exact iff_of_eq (congrArg (_ = ·) (evenOrientation_reverse odd pos f g inferInstance))

omit g in
theorem even_witt_order : addOrderOf (classOf X) = 0 :=
  (even_propertyS odd pos e h).order_zero
    (mt (even_witt_neg_iff odd pos e h e h).mp (Complex.primitive_ne_inv (by omega)
      (evenOrientation_primitive odd pos e h inferInstance)))

end Criterion

namespace EvenWitt

abbrev Realization (ℓ : ℕ) := BraidedRealization.{1,0,0} ℂ (evenTable_laws ℓ)

/-- Pick a realization with primitive braid parameter z. -/
def realization (z : RootLabel (ℓ+2)) : Realization ℓ :=
  (((even_braided_classes odd pos).exists_iff z.val).mp z.property).choose

theorem parameter (z : RootLabel (ℓ+2)) :
    evenBraidParameter odd pos (realization odd pos z) = z.val :=
  (((even_braided_classes odd pos).exists_iff z.val).mp z.property).choose_spec

def model (z : RootLabel (ℓ+2)) : Witt.Model ℂ :=
  let P := realization odd pos z
  ofCategory ℂ P.C (even_nondegenerate odd pos P.labels P.table_eq)

abbrev labels (z : RootLabel (ℓ+2)) : Fin (ℓ/2+1) ≃ SimpleClass (model odd pos z).C :=
  (realization odd pos z).labels

theorem table (z : RootLabel (ℓ+2)) :
    categoryTable ℂ (labels odd pos z) = evenTable ℓ :=
  (realization odd pos z).table_eq

theorem orientation (z : RootLabel (ℓ+2)) :
    evenOrientation odd pos (labels odd pos z) (table odd pos z) inferInstance = z.val := by
  refine Eq.trans ?_ (parameter odd pos z)
  apply (evenOrientation_model odd pos _ _ _).mp
  exact (isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨.refl⟩

/-- The primitive-root parametrization with its exact Witt relations. -/
def family : PrimitiveFamily (ℓ+2) where
  gt := by omega
  model := model odd pos
  property z := even_propertyS odd pos (labels odd pos z) (table odd pos z)
  equal z w := by
    rw [even_witt_eq_iff odd pos _ (table odd pos z) _ (table odd pos w),
      orientation,orientation]
  opposite z w := by
    rw [even_witt_neg_iff odd pos _ (table odd pos z) _ (table odd pos w),
      orientation,orientation]

theorem class_eq {X : Witt.Model ℂ} (e : Fin (ℓ/2+1) ≃ SimpleClass X.C)
    (h : categoryTable ℂ e = evenTable ℓ) :
    classOf X = classOf ((family odd pos).model
      ⟨_,evenOrientation_primitive odd pos e h inferInstance⟩) := by
  let z : RootLabel (ℓ+2) := ⟨_,evenOrientation_primitive odd pos e h inferInstance⟩
  exact (even_witt_eq_iff odd pos e h _ (table odd pos z)).mpr (orientation odd pos z).symm

theorem mem {X : Witt.Model ℂ} (e : Fin (ℓ/2+1) ≃ SimpleClass X.C)
    (h : categoryTable ℂ e = evenTable ℓ) :
    classOf X ∈ (family odd pos).subgroup := by
  rw [class_eq odd pos e h]
  exact (family odd pos).mem _

/-- An integer coordinate for every pair of reciprocal primitive roots. -/
def coordinates :
    (Fin ((ℓ+2).totient / 2) → ℤ) ≃+ (family odd pos).subgroup := by
  have gt : 2 < ℓ+2 := by omega
  exact (integerVectors (RootPair.card gt) (RootPair.half_totient_pos gt)).trans
    (family odd pos).coordinates

end EvenWitt
end CatLib.SlTwo
