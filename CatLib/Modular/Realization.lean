/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:26:20 +08:00
-/
module

public import CatLib.Modular.DatumOfRibbon
public import CatLib.Modular.DatumSymmetries
public import CatLib.TensorCategory.Semisimple.MarkingRecognition
public import CatLib.Modular.CategorificationLabels

/-! # Recognizing a categorification from joint modular data

In characteristic zero a unit-preserving match of S-matrices recovers
the integral coefficients by the inverse Verlinde formula. Matching T
then gives a categorification. In other characteristics the theorem
with a given integral marking still applies. CatLib uses the inverse
twist for T.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

universe u
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
    {C : Type*} [Category* C]

/-- Realization in a braided fusion category, with all basis, matrix and
ribbon data as in `ModularDatum.Categorification`. -/
def IsRealizable {k : Type u} [Field k] (D : ModularDatum k I) : Prop :=
  ∃ (C : Type (u + 1)) (_ : Category.{u} C) (_ : BraidedFusionCategory k C),
    Nonempty (D.Categorification C)

section
variable [IsAlgClosed k] [BraidedFusionCategory k C] {D : ModularDatum k I}

omit [IsAlgClosed k] in
/-- The categorical dimension is the entry of the prescribed vacuum row. -/
theorem Categorification.dimension_eq (Q : D.Categorification C) (i : I) :
    ribbonSimpleDimensionOver k Q.ribbon (Q.indices i) = D.S D.vacuum i := by
  rw [← Q.sMatrix_eq, ModularDimension.vacuum_label Q, sMatrix_vacuum_over]

/-- The inverse diagonal entries of a categorified datum are the twists. -/
theorem Categorification.twistScalar_eq (Q : D.Categorification C) (i : I) :
    twistScalar k Q.ribbon (Q.indices i) = (↑(D.T i)⁻¹ : k) :=
  smul_left_injective k (id_nonzero (Q.indices i).rep)
    ((twistScalar_smul_id k Q.ribbon (Q.indices i)).trans (Q.twist_eq i))

omit [IsAlgClosed k] in
/-- Prescribing a nonsingular S-matrix makes a ribbon structure modular,
in every characteristic. -/
theorem isModular_of_entries (D : ModularDatum k I) (r : RibbonStructure C)
    (e : I ≃ SimpleClass C) (hs : ∀ i j, r.sMatrix k (e i) (e j) = D.S i j) :
    r.IsModular k := by
  refine r.isModular_of_scaled_sMatrix k e (a := 1) ?_ D.invertible_S
  rw [one_smul]
  exact Matrix.ext hs

/-- A based-ring marking plus the two matrix identities suffice in any
characteristic. In positive characteristic the marking retains integral
information that would be lost on reducing the coefficients modulo the characteristic. -/
def categorificationOfMarkedMatrices (D : ModularDatum k I)
    (P : CatLib.Categorification D.based k C) (r : RibbonStructure C)
    (hs : ∀ i j, r.sMatrix k (P.indices i) (P.indices j) = D.S i j)
    (ht : ∀ i, twistScalar k r (P.indices i) = (↑(D.T i)⁻¹ : k)) :
    D.Categorification C where
  toCategorification := P
  ribbon := r
  modular := D.isModular_of_entries r P.indices hs
  sMatrix_eq := hs
  twist_eq i := by rw [← ht, twistScalar_smul_id]

variable [CharZero k] (D : ModularDatum k I) (r : RibbonStructure C)
    (e : I ≃ SimpleClass C) (hu : e D.vacuum = fusionUnitClass k)
    (hs : ∀ i j, r.sMatrix k (e i) (e j) = D.S i j)
    (ht : ∀ i, twistScalar k r (e i) = (↑(D.T i)⁻¹ : k))

include hu hs in
/-- The inverse Verlinde formula and characteristic zero recover the
integer multiplicities without using the T-matrix. -/
theorem matchesCoefficients_of_entries :
    CatLib.Categorification.MatchesCoefficients k D.based e := by
  classical
  let := Fintype.ofEquiv I e
  have hm := D.isModular_of_entries r e hs
  intro i j l
  have eq := D.coeff_cast_of_entries (modularDatumOfRibbon k r hm) e hu hs i j l
  exact (Int.cast_injective (α := k) eq).symm.trans
    ((categorificationOfRibbon k r hm).toCategorification.coeff_eq_finrank k (e i) (e j) (e l))

/-- A matching S-matrix recovers the integral fusion ring under the given
bijection of labels. Matching T then gives the full categorification. -/
def categorificationOfMatrices : D.Categorification C :=
  D.categorificationOfMarkedMatrices (CatLib.Categorification.ofCoefficients k D.based e
    (D.matchesCoefficients_of_entries r e hu hs)) r hs ht

/-- Recognition with a prescribed identification of the simple labels. -/
theorem categorification_indices_iff :
    (∃ Q : D.Categorification C, Q.indices = e) ↔
      ∃ r : RibbonStructure C, e D.vacuum = fusionUnitClass k ∧
        (∀ i j, r.sMatrix k (e i) (e j) = D.S i j) ∧
        ∀ i, twistScalar k r (e i) = (↑(D.T i)⁻¹ : k) := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨Q.ribbon, ModularDimension.vacuum_label Q, Q.sMatrix_eq, Q.twistScalar_eq⟩
  · rintro ⟨r,hu,hs,ht⟩
    exact ⟨D.categorificationOfMatrices r e hu hs ht, rfl⟩

/-- Joint recognition in a chosen braided fusion category over an
algebraically closed field of characteristic zero. The conditions on the
right mention neither modularity nor a ring map. -/
theorem categorification_iff_matrices :
    Nonempty (D.Categorification C) ↔
      ∃ (r : RibbonStructure C) (e : I ≃ SimpleClass C),
        e D.vacuum = fusionUnitClass k ∧
        (∀ i j, r.sMatrix k (e i) (e j) = D.S i j) ∧
        ∀ i, twistScalar k r (e i) = (↑(D.T i)⁻¹ : k) := by
  rw [show Nonempty (D.Categorification C) ↔
      ∃ e : I ≃ SimpleClass C, ∃ Q : D.Categorification C, Q.indices = e from
    ⟨fun ⟨Q⟩ => ⟨_, Q, rfl⟩, fun ⟨_, Q, _⟩ => ⟨Q⟩⟩]
  simp_rw [D.categorification_indices_iff]
  exact exists_comm

end

end CatLib.ModularDatum
