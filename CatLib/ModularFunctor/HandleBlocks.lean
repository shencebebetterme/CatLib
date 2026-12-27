/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:19:39 +08:00
-/
module

public import CatLib.Modular.HandleFormula
public import CatLib.ModularFunctor.SurfaceBlocks

/-! # Dimensions of algebraic surface blocks

The handle object is a finite sum of dual pairs, each occurring once.
The surface block of the ordered boundary labels is the invariant
space of their tensor product preceded by a tensor power of the handle.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) k
local notation "castM" => RingHom.mapMatrix (Nat.castRingHom k)

/-- The two boundary labels paired across the meridian of one handle. -/
def handleSummand (j : Fin (Fintype.card L)) : C :=
  let i := (Fintype.equivFin L).symm j
  i.rep ⊗ (fusionDualClass k i).rep

/-- The semisimple handle `H = ⨁ i, Xᵢ ⊗ Xᵢᘁ`, using representatives
on both sides and a finite enumeration for the biproduct. -/
def handleObject : C := ⨁ handleSummand (C := C) k

/-- Coevaluation in the summand indexed by `j`, with the chosen representative
of the dual label on the right. -/
def handleCoevaluation (j : Fin (Fintype.card L)) : 𝟙_ C ⟶ handleSummand k j :=
  let i := (Fintype.equivFin L).symm j
  let := simple_rightDual k i.rep
  let e : (fusionDualClass k i).rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
  η_ i.rep i.repᘁ ≫ i.rep ◁ e.inv

/-- The vector supported in the tensor-unit summand of the handle object (BK 4.5.3). -/
def handleVacuum : 𝟙_ C ⟶ handleObject k :=
  let j := Fintype.equivFin L u
  handleCoevaluation k j ≫ biproduct.ι (handleSummand k) j

/-- Projecting the vacuum to its unit summand recovers that summand's coevaluation. -/
theorem handleVacuum_π_unit :
    handleVacuum k ≫ biproduct.π (handleSummand k) (Fintype.equivFin L u) =
      handleCoevaluation k (Fintype.equivFin L u) := by
  simp [handleVacuum]

/-- Every other simple-label component of the vacuum vanishes. -/
theorem handleVacuum_π_ne (j : Fin (Fintype.card L)) (hj : Fintype.equivFin L u ≠ j) :
    handleVacuum k ≫ biproduct.π (handleSummand k) j = 0 := by
  simp [handleVacuum, hj]

/-- The actual categorical handle object realizes the regular handle matrix. -/
theorem fusionMatrix_handleObject :
    (castM) (fusionMatrix k (handleObject (C := C) k)) = handleMatrix k := by
  let e := (Fintype.equivFin L).symm
  let V (j) := (e j).rep ⊗ (fusionDualClass k (e j)).rep
  have h : fusionMatrix k (handleObject (C := C) k) =
      ∑ i : L, fusionMatrix k (i.rep ⊗ (fusionDualClass k i).rep) := by
    rw [← Equiv.sum_comp e]
    ext i j
    rw [Matrix.sum_apply]
    exact hom_finrank_map_of_decomposition k (V := V) (Iso.refl _) (tensorRight j.rep) i.rep
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [fusionMatrix_tensor, map_mul]

/-- A chosen object representing all handle pairs followed by the boundary
labels. Maps to this object from the unit are the surface block. -/
def surfaceObject (g : ℕ) (xs : List L) : C :=
  (List.replicate g (handleObject k) ++ xs.map SimpleClass.rep).foldr (· ⊗ ·) (𝟙_ C)

/-- The tensor powers of the vacuum give the algebraic states in BK Remark 4.5.4. -/
def handlebodyState : (g : ℕ) → (𝟙_ C ⟶ surfaceObject (C := C) k g [])
  | 0 => 𝟙 _
  | g + 1 => (λ_ (𝟙_ C)).inv ≫ (handleVacuum k ⊗ₘ handlebodyState g)

variable [BraidedCategory C]

/-- The handle action and boundary insertion act on the regular representation
by the product of their fusion matrices. -/
theorem fusionMatrix_surfaceObject (g : ℕ) (xs : List L) :
    (castM) (fusionMatrix k (surfaceObject k g xs)) =
      (xs.map (labelMatrix k)).prod * (handleMatrix k) ^ g := by
  let H := handleObject (C := C) k
  have move (Y : C) : fusionMatrix k (H ⊗ Y) = fusionMatrix k Y * fusionMatrix k H := by
    rw [← fusionMatrix_tensor]
    ext i j
    exact fusionMultiplicity_congr k (β_ H Y) (Iso.refl _) (Iso.refl _)
  induction g with
  | zero =>
    rw [pow_zero, mul_one]
    unfold surfaceObject
    simp only [List.replicate_zero, List.nil_append]
    induction xs with
    | nil => simp [fusionMatrix_unit]
    | cons i xs ih =>
      simp only [List.map_cons, List.foldr_cons, List.prod_cons]
      rw [fusionMatrix_tensor, map_mul, ih]
  | succ g ih =>
    change (castM) (fusionMatrix k (H ⊗ surfaceObject k g xs)) = _
    rw [move, map_mul, ih, pow_succ, ← mul_assoc]
    rw [show (castM) (fusionMatrix k H) = _ from fusionMatrix_handleObject k]

variable (r : RibbonStructure C) (hm : r.IsModular k)
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r

include hm in
/-- Beauville's formula for the dimension of the algebraic surface block.
The space on the left is definitionally `surfaceBlock (handleObject k) g (xs.map SimpleClass.rep)`. -/
theorem surfaceBlock_verlinde (g : ℕ) (xs : List L) :
    (∑ i : L, d i ^ 2) * (Module.finrank k (𝟙_ C ⟶ surfaceObject k g xs) : k) =
      ∑ a : L, d a ^ 2 * (xs.map (fun i => S a i / d a)).prod *
        ((∑ i : L, d i ^ 2) / d a ^ 2) ^ g := by
  rw [← handle_vacuum_formula k r hm, ← fusionMatrix_surfaceObject]
  have h : fusionMatrix k (surfaceObject k g xs) u u =
      Module.finrank k (𝟙_ C ⟶ surfaceObject k g xs) :=
    (Linear.homCongr k (fusionUnitClassRepIso k)
      (whiskerLeftIso _ (fusionUnitClassRepIso k) ≪≫ ρ_ _)).finrank_eq
  rw [← h]
  rfl

include hm in
/-- The two normalizations of the Verlinde formula for a closed surface.
The integer exponents include the sphere as well as surfaces of positive genus.
Either choice of square root of the global dimension gives the same answer. -/
theorem closedSurface_verlinde {D : k} (hD : D ^ 2 = ∑ i : L, d i ^ 2) (g : ℕ) :
    (Module.finrank k (𝟙_ C ⟶ surfaceObject (C := C) k g []) : k) =
      ∑ a : L, (D / d a) ^ (2 * (g : ℤ) - 2) ∧
    (Module.finrank k (𝟙_ C ⟶ surfaceObject (C := C) k g []) : k) =
      ∑ a : L, ((D⁻¹ • S) u a) ^ (2 - 2 * (g : ℤ)) := by
  have h := ribbonGlobalDimension_ne_zero_over k r hm
  have hD' : D ≠ 0 := fun hz => h (by rw [← hD, hz, zero_pow (by decide : 2 ≠ 0)])
  suffices hf : (Module.finrank k (𝟙_ C ⟶ surfaceObject (C := C) k g []) : k) =
      ∑ a : L, (D / d a) ^ (2 * (g : ℤ) - 2) by
    refine ⟨hf, hf.trans (Finset.sum_congr rfl fun a _ => ?_)⟩
    rw [Matrix.smul_apply, smul_eq_mul, sMatrix_vacuum_over,
      ← neg_sub (2 * (g : ℤ)) 2, zpow_neg, ← inv_zpow, mul_inv_rev, inv_inv, mul_comm _ D, div_eq_mul_inv]
  · apply mul_left_cancel₀ h
    rw [surfaceBlock_verlinde k r hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd := ribbonSimpleDimensionOver_ne_zero k r a
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [zpow_sub₀ (div_ne_zero hD' hd), zpow_mul, zpow_natCast, zpow_ofNat, div_pow D _ 2, hD]
    field_simp

end CatLib.ModularFunctor
