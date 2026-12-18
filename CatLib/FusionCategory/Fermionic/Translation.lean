/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:17:35 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Premodular
public import CatLib.FusionCategory.ModularHeight.IsingPairProduct

/-! # Translation by the transparent fermion -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "D" => ∑ a : L, d a ^ 2

/-- A positive ribbon category with a fermion generating the Müger center. -/
structure Sector (r : RibbonStructure C) where
  positive : PositiveRibbon r
  f : SimpleClass C
  fermion : IsFermion f.rep
  center : ∀ i : SimpleClass C, (∀ Y, Centralizes i.rep Y) ↔ i = u ∨ i = f

namespace Sector
variable (B : Sector r)

/-- The permutation induced by tensoring on the left by the fermion. -/
def flip : Equiv.Perm L := tensorSimplePerm B.f.rep B.fermion.square.some

omit [Fintype L] in
theorem twice (i : L) : B.flip (B.flip i) = i := B.flip.symm_apply_apply i

def rep (i : L) : (B.flip i).rep ≅ B.f.rep ⊗ i.rep :=
  tensorSimplePermRep B.f.rep B.fermion.square.some i

omit [Fintype L] in
theorem central (Y : C) : Centralizes B.f.rep Y := (B.center _).mpr (.inr rfl) Y

omit [Fintype L] in
theorem dim : d B.f = 1 := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension, B.positive.dimension_eq_fpDim, fusionFPDim_rep_of_invertible ℂ B.f B.fermion.invertible,
    Complex.ofReal_one]

omit [Fintype L] in
theorem twist (i : L) : t (B.flip i) = -t i := by
  apply smul_left_injective ℂ (id_nonzero (B.flip i).rep)
  dsimp only
  rw [twistScalar_smul_id]
  apply ModularHeight.twist_iso (B.rep i)
  have h := ModularHeight.twist_pair (B.central i.rep)
    (ModularHeight.fermion_twist B.positive B.fermion) (twistScalar_smul_id ℂ r i).symm
  rw [neg_one_mul] at h
  exact h

theorem free (i : L) : B.flip i ≠ i := by
  intro h
  have e := B.twist i
  rw [h] at e
  have z : t i = 0 := by linear_combination e / 2
  simpa [z] using ribbonTwist_norm_one r i

omit [Fintype L] in
theorem vacuum : B.flip u = B.f := by
  have e := B.rep u ≪≫ whiskerLeftIso B.f.rep (fusionUnitClassRepIso ℂ) ≪≫ ρ_ B.f.rep
  exact (B.flip u).of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨e⟩).trans B.f.of_rep)

theorem right (i j : L) : S i (B.flip j) = S i j := by
  have h : S i B.f = d i := by
    have e : S B.f i = d B.f * d i := r.sMatrix_of_centralizes ℂ _ _ (B.central i.rep)
    rw [sMatrix_swap, e, B.dim, one_mul]
  apply (div_left_inj' (ribbonSimpleDimension_ne_zero r i)).mp
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension, ← hopfLinkCharacter_simple,
    GrothendieckRing.of_iso (B.rep j), GrothendieckRing.of_tensor, map_mul,
    hopfLinkCharacter_simple, hopfLinkCharacter_simple, h, ribbonTrace_id_eq_ribbonSimpleDimension,
    div_self (ribbonSimpleDimension_ne_zero r i), one_mul]

theorem left (i j : L) : S (B.flip i) j = S i j := by
  rw [sMatrix_swap, B.right, sMatrix_swap]

theorem dimension (i : L) : d (B.flip i) = d i := by
  exact (sMatrix_vacuum_over ℂ r (B.flip i)).symm.trans
    ((B.right u i).trans (sMatrix_vacuum_over ℂ r i))

end Sector

end CatLib.Fermionic
