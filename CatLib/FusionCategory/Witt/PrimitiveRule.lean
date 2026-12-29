/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:23 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FieldRules
public import CatLib.FusionCategory.Witt.PropertySField
public import CatLib.FusionCategory.Witt.PrimitiveFamily
public import CatLib.FusionCategory.SuperWitt.PropertySImage

/-! # Anisotropic fusion rules classified by one primitive twist

The adjoint families have a distinguished simple object whose twist is
a fixed invertible power of the cyclotomic parameter. Their realizations
are nondegenerate and have a unique ribbon structure. We collect the
common recognition and generation arguments, including arbitrary
algebraically closed ground fields of characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory FusionTable FusionCenter
open scoped Classical DirectSum
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {m n : ℕ}

/-- Realization and measurement data for a primitive-root family.
The observed twist at label i is the d-th power of the family parameter. -/
structure PrimitiveRule (F : PrimitiveFamily m) (t : FusionTable n) (i : Fin n) (d : ℕ) : Prop where
  coprime : d.Coprime m
  realizes : ∀ z, RealizesRule t (F.model z)
  nondegenerate : ∀ (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C]
    (e : Fin n ≃ SimpleClass C), categoryTable ℂ e = t → IsMugerNondegenerate C
  ribbons : ∀ (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C]
    (e : Fin n ≃ SimpleClass C), categoryTable ℂ e = t → Nonempty (Unique (RibbonStructure C))
  property : ∀ X : Model ℂ, RealizesRule t X → X.PropertyS
  measure : ∀ (X : Model ℂ) (e : Fin n ≃ SimpleClass X.C), categoryTable ℂ e = t →
    ∀ r : RibbonStructure X.C, ∃ z, classOf X = classOf (F.model z) ∧
      twistScalar ℂ r (e i) = z.val ^ d

namespace PrimitiveRule
variable {F : PrimitiveFamily m} {t : FusionTable n} {i : Fin n} {d : ℕ}
    (a : PrimitiveRule F t i d)
include a

theorem classification : ClassifiesRule t F.model where
  realizes := a.realizes
  anisotropic X h := (a.property X h).anisotropic
  distinct := fun x y e => Subtype.ext ((F.equal x y).mp e)
  covers X h := by
    obtain ⟨e,p⟩ := h.exists_categoryTable
    obtain ⟨r⟩ := a.ribbons _ e p
    obtain ⟨z,u,_⟩ := a.measure X e p r.default
    exact ⟨z,u⟩

theorem subgroup_eq : ruleSubgroup ℂ t = F.subgroup :=
  le_antisymm (a.classification.subgroup_le.mpr F.mem)
    (F.subgroup_le.mpr fun z => (a.realizes z).mem)

section Field
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

theorem map_subgroup :
    (ruleSubgroup k t).map (fieldComparison k).toAddMonoidHom = F.subgroup :=
  (fieldComparison_ruleSubgroup k t).trans a.subgroup_eq

/-- One infinite cycle for each reciprocal pair of primitive roots. -/
def coordinates : (⨁ _ : RootPair m, ℤ) ≃+ ruleSubgroup k t :=
  F.coordinates.trans (comparisonSubgroup k (a.map_subgroup k))

@[simp] theorem coordinates_of (j : RootPair m) (x : ℤ) :
    (a.coordinates k (DirectSum.of (fun _ => ℤ) j x)).val =
      x • classOf ((F.generator j).overField k) := by
  apply (fieldComparison k).injective
  rw [coordinates,AddEquiv.trans_apply,comparisonSubgroup_val,F.coordinates_of,
    map_zsmul,Model.overField_class]

def finiteCoordinates : (Fin (m.totient/2) → ℤ) ≃+ ruleSubgroup k t :=
  (integerVectors (RootPair.card F.gt) (RootPair.half_totient_pos F.gt)).trans (a.coordinates k)

theorem property_over {X : Model k} (h : RealizesRule t X) : X.PropertyS :=
  X.complexRepresentative_propertyS.mp
    (a.property _ (X.complexRepresentative_realizes.mpr h))

theorem order {X : Model k} (h : RealizesRule t X) : addOrderOf (classOf X) = 0 := by
  obtain ⟨z,e⟩ := a.classification.covers _ (X.complexRepresentative_realizes.mpr h)
  rw [← (fieldComparison k).addOrderOf_eq,← X.complexRepresentative_class,e,F.order]

theorem subgroup_le_propertyS : ruleSubgroup k t ≤ propertySSubgroup k :=
  ruleSubgroup_le.mpr fun _ h => (a.property_over k h).mem

def superCoordinates :
    (Fin (m.totient/2) → ℤ) ≃+ (ruleSubgroup k t).map (SuperWitt.baseChange k) :=
  (a.finiteCoordinates k).trans (Coordinates.imageOfInjOn _ _
    (SuperWitt.injective_on_propertyS.mono (a.subgroup_le_propertyS k)))

section Realization
variable {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (e : Fin n ≃ SimpleClass C) (h : categoryTable k e = t)
include h

theorem nondegenerate_over : IsMugerNondegenerate C :=
  (relabels_iff_exists_categoryTable.mpr ⟨e,h⟩).nondegenerate_of_complex a.nondegenerate

theorem unique_ribbon : Nonempty (Unique (RibbonStructure C)) := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨D,c,b,⟨q⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  obtain ⟨u⟩ := a.ribbons D _ ((q.table e).symm.trans h)
  exact ⟨q.ribbonEquiv.unique⟩

end Realization
end Field
end PrimitiveRule
end CatLib.Witt
