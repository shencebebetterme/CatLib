/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:50:53 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertySCoordinates
public import CatLib.NumberTheory.PrimitiveRootPairs
public import CatLib.NumberTheory.ReciprocalPair

/-! # Property S families parametrized by primitive roots

When reversing the braiding inverts a primitive root parameter, a pair of
reciprocal roots contributes one free generator. The underlying cyclic
subgroup is independent of the orientation chosen for the generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open scoped DirectSum Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Primitive-root labels modulo the involution of taking reciprocals. -/
abbrev RootPair (n : ℕ) := {t : ℂ // ∃ z : ℂ, IsPrimitiveRoot z n ∧ t = z + z⁻¹}

abbrev RootLabel (n : ℕ) := {z : ℂ // IsPrimitiveRoot z n}

variable {n : ℕ}

namespace RootPair

/-- Choose one orientation. -/
def root (x : RootPair n) : RootLabel n :=
  ⟨x.property.choose,x.property.choose_spec.1⟩

def ofRoot (z : RootLabel n) : RootPair n :=
  ⟨z.val + z.val⁻¹,z.val,z.property,rfl⟩

@[simp] theorem ofRoot_root (x : RootPair n) : ofRoot x.root = x :=
  Subtype.ext x.property.choose_spec.2.symm

theorem ofRoot_eq_iff (h : 2 < n) (z w : RootLabel n) :
    ofRoot z = ofRoot w ↔ z.val = w.val ∨ z.val = w.val⁻¹ :=
  Subtype.ext_iff.trans
    (add_inv_eq_add_inv_iff (z.property.ne_zero (by omega)) (w.property.ne_zero (by omega)))

theorem card (h : 2 < n) : Nat.card (RootPair n) = n.totient / 2 :=
  Complex.natCard_primitivePairs h (fun z => z + z⁻¹)
    (fun _ _ z w => add_inv_eq_add_inv_iff (z.ne_zero (by omega)) (w.ne_zero (by omega)))

theorem half_totient_pos (h : 2 < n) : 0 < n.totient / 2 := by
  have ep := Nat.totient_pos.mpr (show 0 < n by omega)
  obtain ⟨r,t⟩ := Nat.totient_even h
  omega

theorem finite (h : 2 < n) : Finite (RootPair n) :=
  (Nat.card_pos_iff.mp ((card h).symm ▸ half_totient_pos h)).2

end RootPair

/-- A primitively parametrized family of braided categories with property S. -/
structure PrimitiveFamily (n : ℕ) where
  gt : 2 < n
  model : RootLabel n → Model ℂ
  property : ∀ z, (model z).PropertyS
  equal : ∀ z w, classOf (model z) = classOf (model w) ↔ z.val = w.val
  opposite : ∀ z w, classOf (model z) = -classOf (model w) ↔ z.val = w.val⁻¹

namespace PrimitiveFamily

variable (F : PrimitiveFamily n)

theorem order (z : RootLabel n) : addOrderOf (classOf (F.model z)) = 0 :=
  (F.property z).order_zero (mt (F.opposite z z).mp (Complex.primitive_ne_inv F.gt z.property))

def generator (i : RootPair n) : Model ℂ := F.model i.root

theorem generator_or_reverse (z : RootLabel n) :
    classOf (F.generator (RootPair.ofRoot z)) = classOf (F.model z) ∨
    classOf (F.generator (RootPair.ofRoot z)) = -classOf (F.model z) := by
  rw [generator,F.equal,F.opposite,← RootPair.ofRoot_eq_iff F.gt,RootPair.ofRoot_root]

theorem cycle (z : RootLabel n) :
    AddSubgroup.zmultiples (classOf (F.generator (RootPair.ofRoot z))) =
      AddSubgroup.zmultiples (classOf (F.model z)) := by
  rcases F.generator_or_reverse z with e|e
  · rw [e]
  rw [e,AddSubgroup.zmultiples_neg]

theorem separated (i j : RootPair n) :
    classOf (F.generator i) = classOf (F.generator j) ∨
      classOf (F.generator i) = -classOf (F.generator j) → i = j := by
  rw [generator,generator,F.equal,F.opposite,← RootPair.ofRoot_eq_iff F.gt,
    RootPair.ofRoot_root,RootPair.ofRoot_root]
  exact id

/-- A concrete presentation by all primitive-root models, with both orientations. -/
def subgroup : AddSubgroup (WittGroup ℂ) :=
  ⨆ i : RootPair n, AddSubgroup.zmultiples (classOf (F.generator i))

theorem mem (z : RootLabel n) : classOf (F.model z) ∈ F.subgroup := by
  have h := le_iSup (fun i : RootPair n => AddSubgroup.zmultiples (classOf (F.generator i)))
    (RootPair.ofRoot z)
  exact AddSubgroup.zmultiples_le.mp ((F.cycle z).symm.le.trans h)

theorem subgroup_le {H : AddSubgroup (WittGroup ℂ)} :
    F.subgroup ≤ H ↔ ∀ z, classOf (F.model z) ∈ H :=
  ⟨fun h z => h (F.mem z),fun h => iSup_le fun i => AddSubgroup.zmultiples_le.mpr (h i.root)⟩

def coordinates : (⨁ _ : RootPair n, ℤ) ≃+ F.subgroup :=
  PropertySProduct.coordinates F.generator (fun i => F.property i.root) F.separated
    (m:=fun _ => 0) (fun i => F.order i.root)

@[simp] theorem coordinates_of (i : RootPair n) (z : ℤ) :
    (F.coordinates (DirectSum.of (fun _ => ℤ) i z)).val = z • classOf (F.generator i) :=
  PropertySProduct.coordinates_of F.generator (fun i => F.property i.root) F.separated
    (m:=fun _ => 0) (fun i => F.order i.root) i z

end PrimitiveFamily

/-- A finite direct sum with a prescribed number of generators can also be
indexed by ordinary integer vectors. -/
def integerVectors {I : Type*} {r : ℕ} (card : Nat.card I = r) (pos : 0 < r) :
    (Fin r → ℤ) ≃+ (⨁ _ : I, ℤ) := by
  have : Finite I := (Nat.card_pos_iff.mp (card.symm ▸ pos)).2
  let := Fintype.ofFinite I
  exact (AddEquiv.arrowCongr (Finite.equivFinOfCardEq card).symm (AddEquiv.refl ℤ)).trans
    (DirectSum.linearEquivFunOnFintype ℤ I (fun _ => ℤ)).symm.toAddEquiv

end CatLib.Witt
