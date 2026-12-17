/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:14:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedProduct
public import CatLib.TensorCategory.Semisimple.Grading

/-! # The universal grading of a Deligne product

The grading by pairs of universal degrees is universal. To prove injectivity,
restrict the universal grading of the product to each factor. Every simple
pair is the tensor product of its two factor labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory GrothendieckRing Frobenius
attribute [local instance] fusionProductCategory
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k]
    (C D : Type (u+1)) [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
local notation "Q" => FusionProduct k C D
local notation "P" => pairClasses k C D
local notation "U" => semisimpleUniversalGrading k
local notation "G" => semisimpleUniversalGradingGroup k
local notation "B" => compositionPositiveBasis k

theorem coeff_ne_zero_iff_multiplicity {A : Type (u+1)} [Category.{u} A]
    [FusionCategory k A] (i j l : SimpleClass A) :
    (B).coeff i j l ≠ 0 ↔ fusionMultiplicity k i.rep j.rep l.rep ≠ 0 := by
  rw [composition_coeff_ne_zero_iff k (IsMultifusionCategory.semisimple k),
    fusionMultiplicity, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]

theorem pair_coeff_iff (i j l : SimpleClass C × SimpleClass D) :
    (B).coeff (P i) (P j) (P l) ≠ 0 ↔
    (B).coeff i.1 j.1 l.1 ≠ 0 ∧ (B).coeff i.2 j.2 l.2 ≠ 0 := by
  simp only [coeff_ne_zero_iff_multiplicity, pairMultiplicity, mul_ne_zero_iff]

/-- The product grading, using the universal presentations on the two factors. -/
def pairGrading : SemisimpleGrading k Q (G C × G D) where
  degree a := ((U C).degree ((P).symm a).1, (U D).degree ((P).symm a).2)
  mul_degree a b c hn := by
    obtain ⟨i, rfl⟩ := (P).surjective a
    obtain ⟨j, rfl⟩ := (P).surjective b
    obtain ⟨l, rfl⟩ := (P).surjective c
    obtain ⟨h, h'⟩ := (pair_coeff_iff k C D i j l).mp hn
    simp only [Equiv.symm_apply_apply, Prod.mk_mul_mk]
    exact Prod.ext ((U C).mul_degree _ _ _ h) ((U D).mul_degree _ _ _ h')

theorem pairGrading_lift (i : SimpleClass C) (j : SimpleClass D) :
    (pairGrading k C D).lift _ ((U Q).degree (P (i,j))) =
      ((U C).degree i, (U D).degree j) :=
  ((pairGrading k C D).lift_degree _ _).trans (by simp [pairGrading])

private theorem unit_coeff {A : Type (u+1)} [Category.{u} A] [FusionCategory k A]
    (i : SimpleClass A) :
    (B).coeff (fusionUnitClass k) i i ≠ 0 ∧ (B).coeff i (fusionUnitClass k) i ≠ 0 := by
  let e := fusionUnitClassRepIso (C := A) k
  let f := whiskerRightIso e i.rep ≪≫ λ_ i.rep
  let g := whiskerLeftIso i.rep e ≪≫ ρ_ i.rep
  simp only [composition_coeff_ne_zero_iff k (IsMultifusionCategory.semisimple k)]
  exact ⟨⟨f.inv, fun h => id_nonzero i.rep (by rw [← f.inv_hom_id, h, Limits.zero_comp])⟩,
    ⟨g.inv, fun h => id_nonzero i.rep (by rw [← g.inv_hom_id, h, Limits.zero_comp])⟩⟩

theorem pairGrading_bijective : Function.Bijective ((pairGrading k C D).lift _) := by
  let c := fusionUnitClass (C := C) k
  let d := fusionUnitClass (C := D) k
  let γ : SemisimpleGrading k C (G Q) := {
    degree i := (U Q).degree (P (i,d))
    mul_degree i j l h := (U Q).mul_degree _ _ _
      ((pair_coeff_iff k C D (i,d) (j,d) (l,d)).mpr ⟨h,(unit_coeff k d).1⟩) }
  let δ : SemisimpleGrading k D (G Q) := {
    degree j := (U Q).degree (P (c,j))
    mul_degree i j l h := (U Q).mul_degree _ _ _
      ((pair_coeff_iff k C D (c,i) (c,j) (c,l)).mpr ⟨(unit_coeff k c).1,h⟩) }
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨p, rfl⟩ := semisimpleUniversalGrading_faithful k
      (IsMultifusionCategory.semisimple k) x
    obtain ⟨⟨i,j⟩, rfl⟩ := (P).surjective p
    rw [MonoidHom.mem_ker, pairGrading_lift, Prod.mk_eq_one] at hx
    have hi : γ.degree i = 1 := (γ.lift_degree _ i).symm.trans
      (by change γ.lift _ ((U C).degree i) = _; rw [hx.1, map_one])
    have hj : δ.degree j = 1 := (δ.lift_degree _ j).symm.trans
      (by change δ.lift _ ((U D).degree j) = _; rw [hx.2, map_one])
    exact ((U Q).mul_degree _ _ _ ((pair_coeff_iff k C D (i,d) (c,j) (i,j)).mpr
      ⟨(unit_coeff k i).2, (unit_coeff k j).1⟩)).trans
      (show γ.degree i * δ.degree j = 1 by rw [hi, hj, one_mul])
  · rintro ⟨x,y⟩
    obtain ⟨i,rfl⟩ := semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple k) x
    obtain ⟨j,rfl⟩ := semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple k) y
    exact ⟨_, pairGrading_lift k C D i j⟩

/-- The universal grading group of a Deligne product is the direct product. -/
def universalGradingProduct : G Q ≃* G C × G D :=
  MulEquiv.ofBijective _ (pairGrading_bijective k C D)

theorem universalGradingProduct_degree (i : SimpleClass C) (j : SimpleClass D) :
    universalGradingProduct k C D ((U Q).degree (P (i,j))) =
      ((U C).degree i, (U D).degree j) :=
  pairGrading_lift k C D i j

end CatLib.DeligneTensorProduct
