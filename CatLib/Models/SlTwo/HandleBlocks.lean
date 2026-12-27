/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:12:55 +08:00
-/
module

public import CatLib.Models.SlTwo.HandleMultiplicity
public import CatLib.Models.SlTwo.Adjoint
public import CatLib.ModularFunctor.HandleBlocks

/-! # Paired fusion paths compute the categorical SU(2) surface rank
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory ModularFunctor FusionCenter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (k : ℕ) [Fintype (SimpleClass (SU2 k))]
local notation "H" => handleMatrix (C := SU2 k) ℂ

theorem labelMatrix_apply (a b c : Weight k) :
    labelMatrix ℂ (labels k a) (labels k c) (labels k b) = (fusion k a b c : ℂ) := by
  exact congrArg Nat.cast (label_multiplicity k a b c)

/-- The matrix coefficient of the iterated handle insertion counts all
paired colourings, with boundary condition `c`. -/
theorem handleMatrix_pow_apply (g : ℕ) (c : Weight k) :
    (H ^ g) (labels k c) (labels k 0) = (handleMultiplicity k g c : ℂ) := by
  induction g generalizing c with
  | zero =>
    rw [pow_zero,Matrix.one_apply,handleMultiplicity_zero]
    by_cases h : c = 0
    · subst c; simp
    have hv : c.val ≠ 0 := fun e => h (Fin.ext e)
    simp only [Equiv.apply_eq_iff_eq,h,hv,↓reduceIte,Nat.cast_zero]
  | succ g ih =>
    rw [pow_succ',handleMultiplicity_succ]
    nth_rw 1 [show H = ∑ a : Weight k, labelMatrix ℂ (labels k a) *
          labelMatrix ℂ (fusionDualClass ℂ (labels k a)) from
        (Equiv.sum_comp (labels k) (fun i => labelMatrix ℂ i *
          labelMatrix ℂ (fusionDualClass ℂ i))).symm]
    rw [Finset.sum_mul,Matrix.sum_apply,Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [label_dual,Matrix.mul_assoc,Matrix.mul_apply,← Equiv.sum_comp (labels k),Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [labelMatrix_apply,Matrix.mul_apply,← Equiv.sum_comp (labels k),Finset.mul_sum,Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [labelMatrix_apply,ih,Nat.cast_mul,Nat.cast_mul,mul_assoc]

/-- The categorical genus-`g` block with outgoing label `c` has dimension
equal to the number of paths through paired labels. -/
theorem finrank_surfaceObject (g : ℕ) (c : Weight k) :
    Module.finrank ℂ ((labels k c).rep ⟶ surfaceObject ℂ (C := SU2 k) g []) =
      handleMultiplicity k g c := by
  let Y := surfaceObject ℂ (C := SU2 k) g []
  have h := fusionMatrix_surfaceObject (C := SU2 k) ℂ g []
  simp only [List.map_nil,List.prod_nil,one_mul] at h
  have hm : fusionMatrix ℂ Y (labels k c) (labels k 0) =
      Module.finrank ℂ ((labels k c).rep ⟶ Y) := by
    rw [label_zero]
    exact (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso _ (fusionUnitClassRepIso ℂ) ≪≫
      ρ_ _)).finrank_eq
  rw [← hm]
  apply Nat.cast_injective (R := ℂ)
  rw [← handleMatrix_pow_apply k g c,← h]
  rfl

/-- In particular the normalizing dimension is the vacuum block rank. -/
theorem finrank_closed_surface (g : ℕ) :
    Module.finrank ℂ (𝟙_ (SU2 k) ⟶ surfaceObject ℂ (C := SU2 k) g []) =
      handleMultiplicity k g 0 := by
  refine Eq.trans ?_ (finrank_surfaceObject k g 0)
  rw [label_zero]
  exact (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ).symm (Iso.refl _)).finrank_eq

end CatLib.SlTwo.SU2
