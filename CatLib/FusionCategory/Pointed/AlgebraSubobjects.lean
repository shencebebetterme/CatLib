/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:36:13 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.AlgebraFactorization
public import CatLib.FusionCategory.Pointed.AlgebraIntervals
public import Mathlib.CategoryTheory.Subobject.Basic

/-! # Pointed étale subalgebras inside one algebra

Here the subobjects live in the category of internal monoids. Thus
equality requires an algebra isomorphism commuting with the two
inclusions into the *fixed* ambient algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding CondensableAlgebraClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- The actual subalgebras with connected étale, pointed domain. -/
def pointedEtaleSubalgebras (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (Z : C) [MonObj Z] :
    Set (Subobject (Mon.mk Z)) :=
  {P | IsConnectedEtaleAlgebraObject k (P : Mon C).X ∧ pointedSubcategory (P : Mon C).X}

namespace IsConnectedEtaleAlgebraObject

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {Z : C} [MonObj Z]
    (z : IsConnectedEtaleAlgebraObject k Z)

include z in
/-- A pointed étale subalgebra lies in any connected étale
subalgebra with sufficiently large invertible support. -/
theorem subobject_le_iff_support_le (P Q : Subobject (Mon.mk Z))
    (a : IsConnectedEtaleAlgebraObject k (P : Mon C).X)
    (b : IsConnectedEtaleAlgebraObject k (Q : Mon C).X)
    (p : pointedSubcategory (P : Mon C).X) :
    P ≤ Q ↔ a.invertibleSupport ≤ b.invertibleSupport := by
  constructor
  · intro le
    let f := Subobject.ofLE P Q le
    exact a.invertibleSupport_mono b ((of_le_of_iff a b).mpr ⟨f.hom, inferInstance⟩)
  · intro le
    obtain ⟨f, ⟨m, eq⟩, _⟩ :=
      (a.existsUnique_factor_iff_support_le b z p P.arrow.hom Q.arrow.hom).mpr le
    exact Subobject.le_of_comm (Mon.ofHom f) (Mon.Hom.ext eq)

/-- Forgetting the inclusion reflects the order and identifies the
actual pointed subalgebras of Z with the full interval of classes
below its pointed part. -/
def pointedSubobjectOrderIso :
    pointedEtaleSubalgebras k Z ≃o Set.Iic (pointedPart (of z)) := by
  let f (P : pointedEtaleSubalgebras k Z) : Set.Iic (pointedPart (of z)) :=
    ⟨of P.property.1, (le_pointedPart_iff_le_and_pointed _ _).mpr
      ⟨(of_le_of_iff P.property.1 z).mpr ⟨P.val.arrow.hom, inferInstance⟩,
       (pointedPart_of_eq_self_iff P.property.1).mpr P.property.2⟩⟩
  have le (P Q : pointedEtaleSubalgebras k Z) : f P ≤ f Q ↔ P ≤ Q :=
    (P.property.1.le_iff_of_pointed Q.property.1 P.property.2).trans
      (z.subobject_le_iff_support_le P.val Q.val P.property.1 Q.property.1 P.property.2).symm
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f le) ?_
  rintro ⟨x, hx⟩
  revert hx
  refine Quotient.inductionOn x ?_
  intro X hx
  have a : IsConnectedEtaleAlgebraObject k X.obj.X := X.property
  obtain ⟨sub, pt⟩ := (le_pointedPart_iff_le_and_pointed (of a) (of z)).mp hx
  obtain ⟨i, m, mono⟩ := (of_le_of_iff_embedding a z).mp sub
  let u := Mon.ofHom i
  let : Mono u := (Mon.forget C).mono_of_mono_map mono
  let P := Subobject.mk u
  let e : (P : Mon C) ≅ Mon.mk X.obj.X := Subobject.underlyingIso u
  let e' : X.obj.X ≅ (P : Mon C).X := (Mon.forget C).mapIso e.symm
  let : IsMonHom e'.hom := e.inv.isMonHom_hom
  have b : IsConnectedEtaleAlgebraObject k (P : Mon C).X := a.of_iso e'
  have eq : of b = of a := (of_eq_of_iff b a).mpr ⟨e⟩
  have p := (pointedPart_of_eq_self_iff b).mp (by rw [eq, pt])
  exact ⟨⟨P, b, p⟩, Subtype.ext eq⟩

@[simp] theorem pointedSubobjectOrderIso_val (P : pointedEtaleSubalgebras k Z) :
    (z.pointedSubobjectOrderIso P).val = of P.property.1 := rfl

/-- Subgroups of the maximal pointed support correspond exactly to
subobjects of Z with connected étale, pointed domain. -/
def pointedSubobjectIntervalOfEq {H : Subgroup (Skeleton C)ˣ}
    (eq : (support (pointedPart (of z))).val = H) :
    pointedEtaleSubalgebras k Z ≃o Subgroup H :=
  z.pointedSubobjectOrderIso.trans (pointedIntervalOfEq (of z) eq)

/-- Intrinsic form of the subgroup lattice theorem. -/
abbrev pointedSubobjectInterval :
    pointedEtaleSubalgebras k Z ≃o Subgroup (support (pointedPart (of z))).val :=
  z.pointedSubobjectIntervalOfEq rfl

variable {H : Subgroup (Skeleton C)ˣ} (eq : (support (pointedPart (of z))).val = H)

@[simp] theorem pointedSubobjectIntervalOfEq_map (P : pointedEtaleSubalgebras k Z) :
    (z.pointedSubobjectIntervalOfEq eq P).map H.subtype = P.property.1.invertibleSupport :=
  pointedIntervalOfEq_map (of z) eq (z.pointedSubobjectOrderIso P)

theorem fpDim_pointedSubobjectIntervalOfEq (P : pointedEtaleSubalgebras k Z) :
    fusionFPDim k (P.val : Mon C).X = Nat.card (z.pointedSubobjectIntervalOfEq eq P) :=
  fpDim_pointedIntervalOfEq (of z) eq (z.pointedSubobjectOrderIso P)

include z in
/-- A subgroup of invertible classes occurs as the exact support of
a unique pointed étale subalgebra precisely when it lies in the
ambient support and its order is nonzero in the field. -/
theorem existsUnique_pointedSubalgebra_iff (K : Subgroup (Skeleton C)ˣ) :
    (∃! P : pointedEtaleSubalgebras k Z, P.property.1.invertibleSupport = K) ↔
      K ≤ z.invertibleSupport ∧ (Nat.card K : k) ≠ 0 := by
  let := finiteUnits k C
  let e := z.pointedSubobjectOrderIso.trans (pointedSupportIic (of z))
  have iff : K ≤ (support (pointedPart (of z))).val ↔
      K ≤ z.invertibleSupport ∧ (Nat.card K : k) ≠ 0 := by
    rw [support_pointedPart, le_inf_iff, le_primeToCharSubgroup_iff]
    rfl
  constructor
  · rintro ⟨P, rfl, _⟩
    exact iff.mp (e P).property
  · intro h
    obtain ⟨P, hp⟩ := e.surjective ⟨K, iff.mpr h⟩
    refine ⟨P, congrArg Subtype.val hp, ?_⟩
    exact fun Q hq => e.injective ((Subtype.ext hq).trans hp.symm)

include z in
theorem pointedSubalgebra_eq_iff (P Q : pointedEtaleSubalgebras k Z) :
    P = Q ↔ P.property.1.invertibleSupport = Q.property.1.invertibleSupport :=
  ⟨fun h => h ▸ rfl, fun h =>
    (z.pointedSubobjectOrderIso.trans (pointedSupportIic (of z))).injective (Subtype.ext h)⟩

end IsConnectedEtaleAlgebraObject
end CatLib
