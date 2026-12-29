/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:42:59 +08:00
-/
module

public import CatLib.Models.Ising.BraidedClassification
public import CatLib.Models.Ising.ChargeRibbon
public import CatLib.FusionCategory.Finiteness.BraidedClasses

/-! # Ribbon equivalence of arbitrary Ising categories

Transporting the two signs along a braided equivalence is bijective. The
positive sign is fixed, so every braided equivalence must preserve the two
signs separately. In particular no braided autoequivalence identifies the
two twists. The resulting sixteen representatives are modular.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionCenter RibbonStructure
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

private theorem bool_fixed (f : Bool ≃ Bool) (h : f false = false) (b : Bool) : f b = b := by
  cases b
  · exact h
  · by_contra ne
    have eq : f true = false := Bool.eq_false_iff.mpr ne
    exact (by decide : true ≠ false) (f.injective (eq.trans h.symm))

namespace Marking
variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D] (Q : Marking C)
include Q

/-- The two ribbon structures on an arbitrary braided Ising category. -/
def ribbons : Bool ≃ RibbonStructure C :=
  Q.charge.numbering.ribbons.trans (equivOfBraided Q.equivalence.equiv).symm

theorem card_ribbon : Nat.card (RibbonStructure C) = 2 := by
  rw [← Nat.card_congr Q.ribbons]
  simp

theorem modular (r : RibbonStructure C) : r.IsModular ℂ :=
  r.isModular_iff_isMugerNondegenerate.mpr Q.nondegenerate

/-- The chosen braided equivalence carries both twists to the corresponding
twists of the standard charged representative. -/
theorem map_ribbons (b : Bool) (X : C) :
    Q.equivalence.equiv.functor.map ((Q.ribbons b).θ.hom.app X) =
      (Q.charge.numbering.ribbons b).θ.hom.app (Q.equivalence.equiv.functor.obj X) :=
  (equivOfBraided_eq_iff Q.equivalence.equiv _ _).mp
    ((equivOfBraided Q.equivalence.equiv).apply_symm_apply _) X

theorem positive : PositiveRibbon (Q.ribbons false) := by
  obtain ⟨r,hr,_⟩ := Q.existsUnique_positive
  have h := (equivOfBraided_eq_iff Q.equivalence.equiv r Q.charge.ribbon).mpr
    (hr.map_app Q.charge.positive _ Q.equivalence.equiv.fullyFaithfulFunctor)
  change PositiveRibbon ((equivOfBraided Q.equivalence.equiv).symm (Q.charge.numbering.ribbons false))
  rw [ModularHeight.IsingNumbering.ribbons_false, ← h, Equiv.symm_apply_apply]
  exact hr

theorem positive_iff (r : RibbonStructure C) : PositiveRibbon r ↔ Q.ribbons.symm r = false := by
  rw [Q.ribbons.symm_apply_eq]
  exact ⟨fun h => ext_twist (h.unique_twist Q.positive), fun e => e.symm ▸ Q.positive⟩

/-- A given braided equivalence preserves the twists on all objects exactly
when the signs agree. -/
theorem map_twist_iff (R : Marking D) (E : LinearBraidedEquivalence ℂ C D)
    (r : RibbonStructure C) (s : RibbonStructure D) :
    (∀ X, E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X)) ↔
      Q.ribbons.symm r = R.ribbons.symm s := by
  let T := equivOfBraided E.equiv
  let f := (Q.ribbons.trans T).trans R.ribbons.symm
  have h : f false = false := by
    apply R.ribbons.symm_apply_eq.mpr
    exact (equivOfBraided_eq_iff E.equiv _ _).mpr
      (Q.positive.map_app R.positive _ E.equiv.fullyFaithfulFunctor)
  rw [← equivOfBraided_eq_iff]
  have eq : R.ribbons.symm (T r) = Q.ribbons.symm r := by
    simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply] using bool_fixed f h (Q.ribbons.symm r)
  rw [← eq]
  exact R.ribbons.symm.injective.eq_iff.symm

/-- Charge and spin sign, read from the full ribbon category. -/
def ribbonParameter (r : RibbonStructure C) : Charge × Bool := (Q.charge, Q.ribbons.symm r)

/-- The complete invariant for linear ribbon equivalence. -/
theorem ribbon_iff_parameter (R : Marking D) (r : RibbonStructure C) (s : RibbonStructure D) :
    EquivalentOver ℂ r s ↔ Q.ribbonParameter r = R.ribbonParameter s := by
  constructor
  · rintro ⟨E,h⟩
    exact Prod.ext ((Q.braided_iff_charge R).mp ⟨E⟩) ((Q.map_twist_iff R E r s).mp h)
  · intro e
    obtain ⟨E⟩ := (Q.braided_iff_charge R).mpr (congrArg Prod.fst e)
    exact ⟨E, (Q.map_twist_iff R E r s).mpr (congrArg Prod.snd e)⟩

end Marking

/-- In the ordering recovered from a positive ribbon, the spin sign
is exactly the second component of the complete invariant. -/
theorem Marking.ribbonParameter_of_numbering {X : Witt.Model ℂ} {r : RibbonStructure X.C}
    {θ : ℂ} (Q : Marking X.C) (n : ModularHeight.IsingNumbering X r θ)
    (h : PositiveRibbon r) (b : Bool) :
    Q.ribbonParameter (n.ribbons b) = (Q.charge,b) := by
  refine Prod.ext rfl ?_
  apply bool_fixed (n.ribbons.trans Q.ribbons.symm) _ b
  exact (Q.positive_iff _).mp (by rw [ModularHeight.IsingNumbering.ribbons_false]; exact h)

/-- The parameter assigned to each actual signed matrix model. -/
@[simp] theorem Charge.ribbonParameter (z : Charge) (b : Bool) :
    z.marking.ribbonParameter (z.numbering.ribbons b) = (z,b) :=
  (z.marking.ribbonParameter_of_numbering z.numbering z.positive b).trans
    (congrArg (fun u => (u,b)) z.marking_charge)

/-- Compare the selected ribbon on any marked category with a specified signed model. -/
theorem Marking.ribbon_equivalent_iff {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (Q : Marking C) (z : Charge) (b c : Bool) :
    EquivalentOver ℂ (Q.ribbons b) (z.numbering.ribbons c) ↔ Q.charge = z ∧ b = c := by
  rw [Q.ribbon_iff_parameter z.marking, Charge.ribbonParameter, Marking.ribbonParameter,
    Equiv.symm_apply_apply, Prod.mk.injEq]

/-- Every ribbon Ising category admits a linear braided equivalence preserving
its twist to exactly one of the sixteen signed models. -/
theorem Marking.existsUnique_ribbon {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (Q : Marking C) (r : RibbonStructure C) :
    ∃! p : Charge × Bool, EquivalentOver ℂ r (p.1.numbering.ribbons p.2) := by
  have criterion (p : Charge × Bool) :
      EquivalentOver ℂ r (p.1.numbering.ribbons p.2) ↔ Q.ribbonParameter r = p := by
    rw [Q.ribbon_iff_parameter p.1.marking, Charge.ribbonParameter]
  exact ⟨Q.ribbonParameter r, (criterion _).mpr rfl, fun p h => ((criterion p).mp h).symm⟩

end CatLib.Ising
