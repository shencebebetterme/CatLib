/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:56:15 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.DistinguishedRows
import CatLib.TensorCategory.HomFinrank
import CatLib.TensorCategory.GrothendieckRing

/-!
# Moments of a complete character table

The reciprocal codegree expansion of the unit extends to the
dimension of any Hom space. It gives the second and third
moments of a column, and the trace of multiplication by a simple.
These identities use arbitrary fusion categories over ℂ having a
full family of one-dimensional characters.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open CatLib.FusionCategory.HomFinrank
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
/-- Duality on the Grothendieck class of any object conjugates the
corresponding character value. -/
theorem _root_.CatLib.character_dual_object (ρ : GrothendieckRing C →+* ℂ) (Y : C) :
    ρ (of (Yᘁ : C)) = conj (ρ (of Y)) := by
  rw [of_eq_sum_simples ℂ (Yᘁ : C),of_eq_sum_simples ℂ Y,map_sum,map_sum,map_sum]
  rw [← Equiv.sum_comp ((fusionDualClass_involutive (C:=C) ℂ).toPerm _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Module.finrank ℂ ((fusionDualClass ℂ i).rep ⟶ (Yᘁ : C)) =
      Module.finrank ℂ (i.rep ⟶ Y) :=
    (finrank_hom_congr (fusionDualClassRepIso ℂ i) (Iso.refl _)).trans
      ((finrank_hom_dual Y (Yᘁ : C) i.rep (i.repᘁ : C)).trans
        (GrothendieckRing.finrank_hom_comm ℂ Y i.rep))
  change ρ ((Module.finrank ℂ ((fusionDualClass ℂ i).rep ⟶ (Yᘁ : C)) : ℤ) • of (fusionDualClass ℂ i).rep) = _
  rw [e,of_iso (fusionDualClassRepIso ℂ i),map_zsmul,map_zsmul,map_zsmul,
    character_dual_eq_conjugate]

variable {J : Type*} [Fintype J] (χ : J → GrothendieckRing C →+* ℂ)
    (inj : Function.Injective χ) (full : Fintype.card J = Fintype.card (SimpleClass C))
include inj full

theorem full_object (X Y : C) :
    ∑ a, χ a (of X) * conj (χ a (of Y)) / dualCodegree (χ a) =
      (Module.finrank ℂ (Y ⟶ X) : ℂ) := by
  let e : I ≃ J := Fintype.equivOfCardEq full.symm
  rw [← e.sum_comp]
  simp_rw [← character_dual_object,← map_mul,← of_tensor]
  refine (full_unit_object (χ ∘ e) (inj.comp e.injective) (X ⊗ (Yᘁ : C))).trans ?_
  apply congrArg Nat.cast
  exact (finrank_hom_congr (fusionUnitClassRepIso ℂ) (Iso.refl _)).trans
    ((tensorRightHomLinearEquiv ℂ (𝟙_ C) Y (Yᘁ : C) X).finrank_eq.symm.trans
      (finrank_hom_congr (λ_ Y) (Iso.refl X)))

theorem full_pair (i j : I) :
    ∑ a, χ a (of i.rep) * conj (χ a (of j.rep)) / dualCodegree (χ a) =
      if i = j then 1 else 0 := by
  rw [full_object χ inj full,finrank_hom_simple_simple]
  simp [← SimpleClass.of_eq_iff,eq_comm]

theorem full_fusion (i j k : I) :
    ∑ a, χ a (of i.rep) * χ a (of j.rep) * conj (χ a (of k.rep)) / dualCodegree (χ a) =
      (fusionMultiplicity ℂ i.rep j.rep k.rep : ℂ) := by
  simp_rw [← map_mul,← of_tensor]
  exact full_object χ inj full _ _


/-- The column sum equals the trace of the corresponding fusion matrix. -/
theorem full_character_trace (i : I) :
    ∑ a, χ a (of i.rep) = ∑ j : I, (fusionMultiplicity ℂ i.rep j.rep j.rep : ℂ) := by
  simp_rw [← full_fusion χ inj full]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have ne : dualCodegree (χ a) ≠ 0 := fun h =>
    (dualCodegree_positive (χ a)).ne' (congrArg Complex.re h)
  simp only [mul_assoc,← Finset.sum_div,← Finset.mul_sum,cross_character,ite_true,
    mul_div_cancel_right₀ _ ne]

omit full in
/-- Parseval's identity for the column sums of any injective family. -/
theorem column_trace_sum_norm :
    ∑ i : I, ‖∑ a, χ a (of i.rep)‖^2 = ∑ a, (dualCodegree (χ a)).re := by
  have v (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x*conj x := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have r (a : J) : ((dualCodegree (χ a)).re:ℂ) = dualCodegree (χ a) := by
    rw [dualCodegree_eq_sum_normSq,Complex.ofReal_re]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,v,r,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp [cross_character,inj.eq_iff]

end CatLib.Codegree
