/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:36:44 +08:00
-/
module

public import CatLib.Models.Ising.ChargeData
public import CatLib.Models.Ising.FusionRules
public import CatLib.FusionCategory.Fermionic.IsingGenerator
public import CatLib.FusionCategory.Witt.SurfaceModels
public import CatLib.TensorCategory.Ribbon.EquivalenceTransport

/-! # Classification of braided Ising categorifications

Mark the fermion as an embedded copy of super vector spaces. The
nonpointed branch of the minimal-extension theorem then supplies
simultaneously the F-symbols, the R-symbols and the positive charge.
Comparing with the matrix model uses linear braided equivalences of the
categories themselves. The charge stays invariant after forgetting the
fermion marking.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

namespace TensorCategory.IsMinimalExtension

/-- On a nonpointed minimal extension the positive central charge specifies
the full marked Ising normal form. -/
theorem isingType_of_nonpointed {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {ι : SVec ℂ ⥤ C} [ι.Braided] [Fintype (SimpleClass C)] (h : IsMinimalExtension ι)
    (np : ¬ IsPointedTensorCategory (C := C)) {r : RibbonStructure C} (hr : PositiveRibbon r) :
    multiplicativeCentralCharge r ^ 8 = -1 ∧
      Sixteen.IsIsingType (multiplicativeCentralCharge r) ι := by
  rcases h.exists_ising_or_pointed with
    ⟨σ,hσ,ho,hu,hf,hall,ht,sq⟩ | ⟨a,_,_,_,_,_,hall,ha⟩
  · exact h.isIsingType_of_isInvariant (h.isInvariant_charge hr) hσ ho hu hf hall ht sq
  · exfalso
    apply np
    intro Y sy
    rcases hall Y sy with u | f | x | y
    · exact isTensorInvertible_unit.of_iso u.some.symm
    · exact h.fermion.invertible.of_iso f.some.symm
    · exact ha.of_iso x.some.symm
    · exact (h.fermion.invertible.tensor ha).of_iso y.some.symm

end TensorCategory.IsMinimalExtension

namespace Ising

namespace Charge

/-- The actual based ring identification on a charged representative. -/
def marking (z : Charge) : Marking z.model.C := by
  let := SimpleClass.fintype ℂ z.model.C
  exact (marking_iff.mpr ⟨z.globalDim,
    Witt.nonpointed_of_primitive (X := z.model) z.positive z.charge z.primitive z.globalDim⟩).some

private theorem compare_charge (z w : Charge) (X Y : Witt.Model ℂ)
    (r : RibbonStructure X.C) (s : RibbonStructure Y.C)
    (p : PositiveRibbon r) (q : PositiveRibbon s)
    (hr : ∀ [Fintype (SimpleClass X.C)], multiplicativeCentralCharge r = z)
    (hs : ∀ [Fintype (SimpleClass Y.C)], multiplicativeCentralCharge s = w)
    (E : LinearBraidedEquivalence ℂ X.C Y.C) : z = w := by
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Y.C
  exact Subtype.ext (hr.symm.trans ((p.charge_equiv q E).trans hs))

/-- The positive charge distinguishes even unmarked braided equivalence classes. -/
theorem braided_iff (z w : Charge) :
    Nonempty (LinearBraidedEquivalence ℂ z.model.C w.model.C) ↔ z = w :=
  ⟨fun ⟨E⟩ => compare_charge z w z.model w.model z.ribbon w.ribbon z.positive w.positive
    z.charge w.charge E, fun e =>
    Eq.ndrec (motive := fun u : Charge => Nonempty (LinearBraidedEquivalence ℂ z.model.C u.model.C))
      ⟨LinearBraidedEquivalence.refl⟩ e⟩

end Charge

namespace Marking
variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D] (Q : Marking C)
include Q

/-- The braided Ising fusion rules force nondegeneracy. -/
theorem nondegenerate : IsMugerNondegenerate C := by
  obtain ⟨d,np⟩ := marking_iff.mp ⟨Q⟩
  exact (Witt.exists_ising_generator d np).1

/-- Every braided Ising category is equivalent to exactly one of the
eight charged categories. No ribbon or unitarity hypothesis is needed. -/
theorem existsUnique_braided :
    ∃! z : Charge, Nonempty (LinearBraidedEquivalence ℂ C z.model.C) := by
  obtain ⟨d,np⟩ := marking_iff.mp ⟨Q⟩
  obtain ⟨_,X,⟨E⟩,_⟩ := Witt.exists_ising_generator d np
  obtain ⟨d',np'⟩ := marking_iff.mp ⟨Q.transport E.equiv⟩
  obtain ⟨i,p⟩ := X.ising_marking d' np'
  let M : MinimalExtension (SVec ℂ) := ⟨X,i,p⟩
  have h : IsMinimalExtension i.F := M.isMinimalExtension
  obtain ⟨r,hr,_⟩ := Mext.exists_positiveRibbon h
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨root,std⟩ := h.isingType_of_nonpointed np' hr
  let z : Charge := ⟨multiplicativeCentralCharge r,root⟩
  obtain ⟨F,br,add,lin,eqv,_⟩ := Sixteen.IsStandard.exists_braided_equivalence std z.standard
  let G : LinearBraidedEquivalence ℂ X.C z.model.C :=
    { equiv := F.asEquivalence, braided := br, additive := add, linear := lin }
  exact ⟨z, ⟨E.trans G⟩, fun w ⟨L⟩ => (w.braided_iff z).mp ⟨L.symm.trans (E.trans G)⟩⟩

/-- The charge parameter recovered from the braiding. -/
def charge : Charge := Q.existsUnique_braided.exists.choose

/-- The linear braided equivalence carrying a categorification to its standard model. -/
def equivalence : LinearBraidedEquivalence ℂ C Q.charge.model.C :=
  Q.existsUnique_braided.exists.choose_spec.some

theorem braided_iff_charge (R : Marking D) :
    Nonempty (LinearBraidedEquivalence ℂ C D) ↔ Q.charge = R.charge := by
  rw [← Charge.braided_iff]
  exact ⟨fun ⟨E⟩ => ⟨(Q.equivalence.symm.trans E).trans R.equivalence⟩,
    fun ⟨E⟩ => ⟨(Q.equivalence.trans E).trans R.equivalence.symm⟩⟩

theorem existsUnique_positive : ∃! r : RibbonStructure C, PositiveRibbon r := by
  have pu := pseudoUnitary_iff_positiveRibbon.mpr ⟨_,Q.charge.positive⟩
  obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp (pu.of_equivalence Q.equivalence.equiv)
  exact ⟨r,hr,fun s hs => RibbonStructure.ext_twist (hs.unique_twist hr)⟩

theorem positive_charge [Fintype (SimpleClass C)] {r : RibbonStructure C} (hr : PositiveRibbon r) :
    multiplicativeCentralCharge r = Q.charge := by
  let := SimpleClass.fintype ℂ Q.charge.model.C
  exact (hr.charge_equiv Q.charge.positive Q.equivalence).trans Q.charge.charge

end Marking

@[simp] theorem Charge.marking_charge (z : Charge) : z.marking.charge = z :=
  (Charge.braided_iff _ _).mp ⟨z.marking.equivalence.symm⟩

end Ising
end CatLib
