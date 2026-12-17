/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:32:59 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Charge

/-! # The vacuum branching object for the adjoint extension of `W(sp₆,4)`

The four weights of integral conformal weight, in increasing order, are
`0`, `2ω₁ + ω₂`, `ω₁ + 2ω₂ + ω₃`, and `4ω₃`. Their multiplicity-free
sum contains the unit once, has trivial twist and has dimension half
the positive dimension root of the ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- The non-vacuum weight of conformal weight one. -/
def adjointWeight : Label := ⟨![2,1,0], by decide⟩

/-- Its rotated complement has conformal weight two. -/
def adjointComplement : Label := flip adjointWeight

theorem adjointWeight_exponent : exponent adjointWeight = 32 := by decide
theorem adjointComplement_exponent : exponent adjointComplement = 64 := by decide

/-- These four weights exhaust all possible simple constituents of a
connected étale algebra, since its positive ribbon twist is trivial. -/
theorem twist_eq_one_iff (i : Label) :
    i.twist = 1 ↔ i = empty ∨ i = adjointWeight ∨ i = adjointComplement ∨ i = rectangle := by
  have prim : IsPrimitiveRoot q 32 := by
    unfold q
    convert Complex.isPrimitiveRoot_exp 32 (by decide) using 2
    push_cast
    ring
  rw [twist_pow, prim.pow_eq_one_iff_dvd]
  exact (show ∀ a : Label, 32 ∣ exponent a ↔
    a = empty ∨ a = adjointWeight ∨ a = adjointComplement ∨ a = rectangle by decide +kernel) i

/-- The vacuum branching object for the conformal embedding
`(sp₆)₄ ⊂ (so₂₁)₁`. -/
def adjointCarrier : S :=
  T ⊞ ((labels adjointWeight).rep ⊞ (labels adjointComplement).rep)

local notation "rS" => RibbonCategory.ribbon (C := S)

/-- The Schur scalar of the ribbon twist in the Dynkin labels of this category. -/
theorem labelled_twist_scalar (i : Label) : twistScalar ℂ rS (labels i) = i.twist :=
  (quantumModel (.C 3) 4).twistScalar_eq i

/-- The twist-free summands exhaust the possible simple constituents
of every connected étale algebra in the ambient WZW category. -/
theorem etale_support (A : S) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (i : Label) (h : Module.finrank ℂ ((labels i).rep ⟶ A) ≠ 0) :
    i = empty ∨ i = rectangle ∨ i = adjointWeight ∨ i = adjointComplement := by
  have s := twistScalar_eq_one_of_occurs ℂ rS A (S_positive.twist_eq_id ha) (labels i) h
  rcases (twist_eq_one_iff i).mp ((labelled_twist_scalar i).symm.trans s) with x | x | x | x
  · exact .inl x
  · exact .inr (.inr (.inl x))
  · exact .inr (.inr (.inr x))
  · exact .inr (.inl x)

private theorem labelled_twist (i : Label) (h : i.twist = 1) :
    (rS).θ.hom.app (labels i).rep = 𝟙 _ := by
  rw [← twistScalar_smul_id ℂ, labelled_twist_scalar, h, one_smul]
  rfl

theorem adjointWeight_twist : (rS).θ.hom.app (labels adjointWeight).rep = 𝟙 _ :=
  labelled_twist _ ((twist_eq_one_iff _).mpr (.inr (.inl rfl)))

theorem adjointComplement_twist : (rS).θ.hom.app (labels adjointComplement).rep = 𝟙 _ :=
  labelled_twist _ ((twist_eq_one_iff _).mpr (.inr (.inr (.inl rfl))))

private theorem biprod_twist {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} {A B : C} (ha : r.θ.hom.app A = 𝟙 _) (hb : r.θ.hom.app B = 𝟙 _) :
    r.θ.hom.app (A ⊞ B) = 𝟙 _ := by
  apply biprod.hom_ext
  · simpa using (r.θ.hom.naturality (biprod.fst : A ⊞ B ⟶ A)).symm.trans
      (by simp [ha] : _ = biprod.fst)
  · simpa using (r.θ.hom.naturality (biprod.snd : A ⊞ B ⟶ B)).symm.trans
      (by simp [hb] : _ = biprod.snd)

theorem adjointCarrier_twist : (rS).θ.hom.app adjointCarrier = 𝟙 _ :=
  biprod_twist (r := rS) (biprod_twist (r := rS) (twist_tensorUnit (rS).toBraidingTwist) J_twist)
    (biprod_twist (r := rS) adjointWeight_twist adjointComplement_twist)

private theorem unit_multiplicity (A B : S) :
    Module.finrank ℂ (𝟙_ S ⟶ A ⊞ B) =
      Module.finrank ℂ (𝟙_ S ⟶ A) + Module.finrank ℂ (𝟙_ S ⟶ B) :=
  (homToBiconeEquiv ℂ (BinaryBiproduct.bicone A B) biprod.total (𝟙_ S)).finrank_eq.trans
    (Module.finrank_prod ..)

private theorem unit_absent (i : Label) (hi : i ≠ empty) :
    Module.finrank ℂ (𝟙_ S ⟶ (labels i).rep) = 0 := by
  let : Simple (𝟙_ S) := FusionCategory.simpleUnit ℂ
  apply finrank_hom_simple_simple_eq_zero_of_not_iso ℂ
  intro e
  apply hi
  apply labels.injective
  rw [labels_empty]
  exact (SimpleClass.of_rep (labels i)).symm.trans (SimpleClass.of_eq_iff.mpr ⟨e.symm⟩)

theorem adjointCarrier_connected : Module.finrank ℂ (𝟙_ S ⟶ adjointCarrier) = 1 := by
  rw [adjointCarrier, unit_multiplicity, regular_etale.2, unit_multiplicity,
    unit_absent adjointWeight (by decide), unit_absent adjointComplement (by decide)]

theorem adjointWeight_fpDim : dim adjointWeight = 7 + 6 * x + 4 * y + 2 * z := by
  rw [dim_eq, show coeff adjointWeight = (7, 6, 4, 2) by decide]
  norm_num

private theorem biprod_dim (A B : S) :
    fusionFPDim ℂ (A ⊞ B) = fusionFPDim ℂ A + fusionFPDim ℂ B := by
  let := SimpleClass.fintype ℂ S
  exact fusionFPDim_bicone ℂ (BinaryBiproduct.bicone A B) biprod.total

theorem adjointCarrier_fpDim : fusionFPDim ℂ adjointCarrier = globalRoot / 2 := by
  rw [adjointCarrier, biprod_dim, regular_fpDim (Iso.refl T), biprod_dim]
  change 2 + (dim adjointWeight + dim (flip adjointWeight)) = _
  rw [dim_flip, adjointWeight_fpDim, globalRoot]
  linear_combination -4 * xy

end CatLib.WZW.SymplecticFour
