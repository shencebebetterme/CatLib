/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:28:48 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Total
public import CatLib.TensorCategory.SelfBraidingTrace

/-! # Fusion rules for the order-two modification

The underlying homogeneous pieces retain their Hom spaces. For two odd
inputs the extra copy of the line can be absorbed into the first input.
This argument applies to both the bosonic and the fermionic modification.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
  {f : C} {L : C → Prop} [Gluing L] (hf : L f) (nd : IsMugerNondegenerate C)

/-- Parity is additive on every simple constituent of a tensor product. -/
theorem label_odd_mul (i j k : SimpleClass C)
    (h : fusionMultiplicity ℂ i.rep j.rep k.rep ≠ 0) :
    (label hf k).odd = ((label hf i).odd ^^ (label hf j).odd) := by
  let := SimpleClass.fintype ℂ C
  have a := (Piece.grade hf).mul_degree i j k (by
    change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ _ * fusionClassBasis ℂ _) _ ≠ 0
    rw [fusionClassBasis_mul_coeff,Nat.cast_ne_zero]
    exact h)
  change sign (label hf k).odd = sign (label hf i).odd * sign (label hf j).odd at a
  revert a
  cases (label hf i).odd <;> cases (label hf j).odd <;> cases (label hf k).odd <;> norm_num [sign]

include nd in
theorem exists_odd_label : ∃ i : SimpleClass C, (label hf i).odd = true := by
  obtain ⟨i,hi⟩ := exists_odd hf nd
  let := Gluing.simple hf
  have e : sign (label hf i).odd = -1 :=
    ScalarMonodromy.unique (Y := i.rep) (Simple.not_isZero f) (label hf i).degree hi
  exact ⟨i,by revert e; cases (label hf i).odd <;> norm_num [sign]⟩

/-- Formula on actual simple representatives after additive completion. -/
theorem label_fusion (i j k : SimpleClass C) :
    fusionMultiplicity ℂ (labels hf nd i).rep (labels hf nd j).rep (labels hf nd k).rep =
      Module.finrank ℂ (k.rep ⟶ tensor f (label hf i).odd (label hf j).odd i.rep j.rep) := by
  refine (fusionMultiplicity_congr ℂ (repIso hf nd i) (repIso hf nd j) (repIso hf nd k)).trans ?_
  refine (TensorCategory.finrank_hom_tensor_map ℂ (includePiece hf nd)
    (label hf k) (label hf i) (label hf j)).trans ?_
  exact (InducedCategory.homLinearEquiv (R := ℂ) (F := Piece.obj (hf := hf))
    (X := label hf k) (Y := (label hf i ⊗ label hf j : Piece hf))).finrank_eq

/-- If the line carries simple `i` to `i'`, the modified product uses
`i'` exactly when both inputs are odd. -/
theorem label_fusion_of_line (i i' j k : SimpleClass C)
    (h : fusionMultiplicity ℂ f i.rep i'.rep ≠ 0) :
    fusionMultiplicity ℂ (labels hf nd i).rep (labels hf nd j).rep (labels hf nd k).rep =
      if (label hf i).odd && (label hf j).odd then fusionMultiplicity ℂ i'.rep j.rep k.rep
      else fusionMultiplicity ℂ i.rep j.rep k.rep := by
  let := (Gluing.invertible hf).isEquivalence_tensorLeft
  let : Simple (f ⊗ i.rep) := simple_obj (tensorLeft f) i.rep
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero h)
  let := mono_of_nonzero_from_simple hu
  let := isIso_of_mono_of_nonzero hu
  let s := (α_ f i.rep j.rep).symm ≪≫ whiskerRightIso (asIso u).symm j.rep
  rw [label_fusion]
  cases (label hf i).odd <;> cases (label hf j).odd <;> first
  | rfl
  | exact (Linear.homCongr ℂ (Iso.refl k.rep) s).finrank_eq

end CatLib.Fermionic.Zest
