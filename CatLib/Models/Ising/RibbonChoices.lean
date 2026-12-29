/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:56:04 +08:00
-/
module

public import CatLib.Models.Ising.Braidings
public import CatLib.Models.Ising.RibbonClassification

/-! # Putting every compatible Ising ribbon structure on a given tensor category

Both the braiding and the twist are structures on the original category.
Their parameter is characterized by a linear braided equivalence that
preserves the twist on all objects. This applies in particular to the
two concrete Tambara–Yamagami categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionCenter RibbonStructure
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace Marking
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

/-- The charged model characterizes the actual braiding. -/
theorem braidings_eq_iff (b : BraidedCategory C) (z : {z : Charge // z.marking.sign = Q.sign}) :
    Q.braidings b = z ↔ letI := b
      Nonempty (LinearBraidedEquivalence ℂ C z.val.model.C) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  rw [Q.braided_iff_charge z.val.marking, Charge.marking_charge, Subtype.ext_iff]
  rfl

/-- Every allowed braided class has exactly one realization on this fixed tensor category. -/
theorem existsUnique_braiding (z : Charge) (h : z.marking.sign = Q.sign) :
    ∃! b : BraidedCategory C, letI := b
      Nonempty (LinearBraidedEquivalence ℂ C z.model.C) := by
  let p := (⟨z,h⟩ : {z : Charge // z.marking.sign = Q.sign})
  exact ⟨Q.braidings.symm p, (Q.braidings_eq_iff _ p).mp (Q.braidings.apply_symm_apply _),
    fun b e => Q.braidings.eq_symm_apply.mpr ((Q.braidings_eq_iff b p).mpr e)⟩

/-- All braiding and ribbon choices on the fixed tensor category. -/
def ribbonChoices : RibbonChoices C ≃ {z : Charge // z.marking.sign = Q.sign} × Bool :=
  (Equiv.sigmaCongrRight (β₂ := fun _ => Bool) (fun b : BraidedCategory C => by
    let := BraidedFusionCategory.ofExisting ℂ C
    exact Q.ribbons.symm)).trans
    ((Equiv.sigmaEquivProd _ _).trans (Q.braidings.prodCongr (Equiv.refl _)))

/-- Recognition on the original tensor category by a twist-preserving equivalence. -/
theorem ribbonChoices_eq_iff (s : RibbonChoices C) (z : {z : Charge // z.marking.sign = Q.sign})
    (b : Bool) :
    Q.ribbonChoices s = (z,b) ↔ letI := s.1
      EquivalentOver ℂ s.2 (z.val.numbering.ribbons b) := by
  let := s.1
  let := BraidedFusionCategory.ofExisting ℂ C
  rw [Q.ribbon_iff_parameter z.val.marking, Charge.ribbonParameter, Prod.ext_iff, Subtype.ext_iff,
    Prod.ext_iff]
  rfl

/-- Every allowed pair of parameters occurs on the fixed category with
one and only one compatible pair of braiding and twist. -/
theorem existsUnique_ribbonChoice (z : Charge) (h : z.marking.sign = Q.sign) (b : Bool) :
    ∃! s : RibbonChoices C, letI := s.1
      EquivalentOver ℂ s.2 (z.numbering.ribbons b) := by
  let p := (⟨z,h⟩ : {z : Charge // z.marking.sign = Q.sign})
  exact ⟨Q.ribbonChoices.symm (p,b),
    (Q.ribbonChoices_eq_iff _ p b).mp (Q.ribbonChoices.apply_symm_apply _),
    fun s e => Q.ribbonChoices.eq_symm_apply.mpr ((Q.ribbonChoices_eq_iff s p b).mpr e)⟩

include Q in
theorem card_ribbonChoices : Nat.card (RibbonChoices C) = 8 := by
  rw [Nat.card_congr Q.ribbonChoices, Nat.card_prod, card_sign_fiber]
  simp

end Marking

/-- Put the specified charged ribbon model on its concrete
Tambara–Yamagami tensor representative. -/
def Charge.tyRibbon (z : Charge) (b : Bool) : RibbonChoices (TensorModel z.marking.sign) :=
  (tensorMarking z.marking.sign).ribbonChoices.symm
    (⟨z, (sign_tensorMarking z.marking.sign).symm⟩, b)

theorem Charge.tyRibbon_equivalent (z : Charge) (b : Bool) :
    letI := (z.tyRibbon b).1
    EquivalentOver ℂ (z.tyRibbon b).2 (z.numbering.ribbons b) :=
  ((tensorMarking z.marking.sign).ribbonChoices_eq_iff _
    ⟨z, (sign_tensorMarking z.marking.sign).symm⟩ b).mp (Equiv.apply_symm_apply _ _)

end CatLib.Ising
