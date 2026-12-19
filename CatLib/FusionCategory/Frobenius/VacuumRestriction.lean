/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:10:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumSize
public import CatLib.FusionCategory.Frobenius.StagePositive
public import CatLib.FusionCategory.Dimension.Gap

/-! # A small moved vacuum restricts to the unit plus a golden simple -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped IntermediateField
open InducedUnit CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e₀" => fusionUnitClass (C := C) ℂ

open Perron

theorem two_terms {J : Type*} [Fintype J] (m : J → ℕ) (g : J → ℝ) (large : ∀ i, 1 ≤ g i)
    {i j : J} (ne : i ≠ j) (mi : m i ≠ 0) (mj : m j ≠ 0)
    (short : (∑ k, (m k : ℝ) * g k) < 3) : (∑ k, (m k : ℝ) * g k) = g i + g j := by
  let c (k : J) : ℕ := (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have le (k : J) : c k ≤ m k := by
    by_cases h : k = i
    · subst k; simpa [c,ne] using Nat.one_le_iff_ne_zero.mpr mi
    by_cases e : k = j
    · subst k; simpa [c,h] using Nat.one_le_iff_ne_zero.mpr mj
    simp [c,h,e]
  have low : (∑ k, (c k : ℝ) * g k) = g i + g j := by
    simp [c,add_mul,ite_mul,sum_add_distrib]
  have eq : m = c := by
    funext k
    by_contra diff
    have hi : (c k : ℝ) + 1 ≤ m k := by exact_mod_cast Nat.succ_le_of_lt ((le k).lt_of_ne (Ne.symm diff))
    have d1 : 1 ≤ ∑ t, ((m t : ℝ) * g t - (c t : ℝ) * g t) := by
      refine le_trans ?_ (single_le_sum (f := fun t => (m t : ℝ)*g t - c t*g t)
        (fun t _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast le t)
          (by linarith [large t]))) (mem_univ k))
      nlinarith [large k]
    rw [sum_sub_distrib,low] at d1
    linarith [large i,large j]
  rwa [eq]

variable {S : ClosedSimpleClasses ℂ C} {p : PivotalStructure C} {σ : ℂ ≃ₐ[ℚ] ℂ}

theorem Vacuum.unit_row {u : SimpleClass (Center S.Category)} (vac : Vacuum S p σ u) :
    localRow S u (e₀) ≠ 0 := by
  obtain ⟨f,nf,_⟩ := vac.1
  let G := S.property.ι
  have ne : G.map f ≠ 0 := fun z => nf (G.map_injective (z.trans (G.map_zero ..).symm))
  let e : (e₀).rep ≅ G.obj (𝟙_ S.Category) := fusionUnitClassRepIso ℂ ≪≫ Functor.Monoidal.εIso G
  have h : G.map f ≫ e.inv ≠ 0 := by
    intro eq
    apply ne
    simpa using congrArg (· ≫ e.hom) eq
  unfold localRow
  rw [simple_hom_finrank_swap ℂ]
  exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,h⟩).ne'

theorem Vacuum.fp_ratio {u : SimpleClass (Center (stageCat C n).Category)}
    (vac : Vacuum (stageCat C n) p σ u) :
    (fusionFPDim ℂ ((stageCat C n).property.ι.obj u.rep.1) : ℂ) = (F) / σ (F) := by
  let S := stageCat C n
  let := SimpleClass.fintype ℂ S.Category
  have eq := vac.2.2 (Complex.ofRealHom.comp (fusionFPCharacter ℂ))
  rw [fp_codegree,RingHom.comp_apply,fusionFPCharacter_of,S.fpDim_obj] at eq
  rw [stage_fp_index n,map_mul,map_natCast,mul_div_mul_left]
  · exact eq
  · apply left_ne_zero_of_mul
    exact (stage_fp_index (C := C) n).symm.trans_ne
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (one_le_fusionGlobalFPDim ℂ C)).ne')


theorem Vacuum.golden {u : SimpleClass (Center (stageCat C n).Category)}
    (vac : Vacuum (stageCat C n) p σ u) (mv : σ (F) ≠ (F))
    (small : ‖(F) / σ (F)‖ ≤ 31/10)
    (nz : localRow (stageCat C n) u a ≠ 0) (ne : (e₀) ≠ a) :
    f a ^ 2 = f a + 1 := by
  let S := stageCat C n
  let X := S.property.ι.obj u.rep.1
  have fp : (fusionFPDim ℂ X : ℂ) = (F) / σ (F) := vac.fp_ratio
  rw [← fp,Complex.norm_real,Real.norm_eq_abs] at small
  have poly := fp_vacuum_gap σ mv X fp ((le_abs_self _).trans small)
  have lt : fusionFPDim ℂ X < 3 := by
    by_contra! ge
    nlinarith
  rw [fusionFPDim_sum_simples] at lt poly
  have e := two_terms (localRow S u) f
    (fun i => one_le_fusionFPDim_of_nonzero ℂ i.rep (Simple.not_isZero _))
    ne vac.unit_row nz lt
  have un : f (e₀) = 1 := (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  change (∑ i, (localRow S u i : ℝ) * f i)^2 - 3 * (∑ i, (localRow S u i : ℝ) * f i) + 1 = 0 at poly
  rw [e,un] at poly
  linarith

end CatLib.Frobenius.Tower.OrbitDegree
