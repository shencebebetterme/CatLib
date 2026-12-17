/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.Pivotal.RadfordCandidate
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # Categorical dimension in rank two

The two traces in the squared norm transform inversely when a simple
double-dual comparison is rescaled. Thus the numerator of the descent
quotient is the intrinsic categorical dimension. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Squared norms of complex simple objects are independent of the choice of
comparison with the double dual. -/
theorem squaredNormOfIso_independent {X : C} [Simple X] (s t : X ≅ (doubleDual C).obj X) :
    squaredNormOfIso ℂ s = squaredNormOfIso ℂ t :=
  FusionCenter.squaredNormOfIso_independent ℂ s t

theorem categoricalDimOfIso_independent
    (s t : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso ℂ s = categoricalDimOfIso ℂ t :=
  FusionCenter.categoricalDimOfIso_independent ℂ s t

variable [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

theorem categoricalDimOfIso_rankTwo (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ) :
    categoricalDimOfIso ℂ s = 1 + (FusionCenter.quantumDimension ℂ (rankTwoLift h x.rep).1.hom)^2 := by
  classical
  let e := fusionUnitClass (C := C) ℂ
  have hn : e ≠ x := hx.symm
  have pair : (Finset.univ : Finset (SimpleClass C)) = {e,x} :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [Finset.card_pair hn, h]) |>.symm
  have eq (i : SimpleClass C) :
      squaredNormOfIso ℂ (s i) = (FusionCenter.quantumDimension ℂ (rankTwoLift h i.rep).1.hom)^2 := by
    let g := (object_selfDual ℂ h i.rep).some
    rw [squaredNormOfIso_independent (s i) (FusionCenter.selfDualLift g),
      FusionCenter.squaredNorm_selfDualLift]
    exact congrArg (fun z => FusionCenter.quantumDimension ℂ z ^ 2) (rankTwoSelfDualExtension_simple h i.rep g).symm
  have ex : categoricalDimOfIso ℂ s = ∑ i, squaredNormOfIso ℂ (s i) := by
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  rw [ex, pair, Finset.sum_pair hn, eq, eq, show FusionCenter.quantumDimension ℂ (rankTwoLift h e.rep).1.hom = 1 from
    rankTwoLift_unit_dimension h, one_pow]

/-- The arithmetic input to spherical descent is ENO's divisibility of the
actual categorical dimension by the Frobenius–Perron global dimension. -/
theorem spherical_of_fourthDual_and_category_ratio
    (hδ : FourthDualTensorCompatible (rankTwoFourthDual h))
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hq : IsIntegral ℤ (categoricalDimOfIso ℂ s / (fusionGlobalFPDim (C := C) ℂ : ℂ))) :
    AdmitsSphericalStructure C := by
  classical
  let l := (Fintype.equivFinOfCardEq h).symm
  let e := (Equiv.swap 0 (l.symm (fusionUnitClass (C := C) ℂ))).trans l
  have hu : e 0 = fusionUnitClass ℂ := by simp [e]
  let x := e 1
  have hx : x ≠ fusionUnitClass ℂ := hu ▸ e.injective.ne (by decide : (1 : Fin 2) ≠ 0)
  let n := fusionMultiplicity ℂ x.rep x.rep x.rep
  have hFP : fusionGlobalFPDim (C := C) ℂ = 1 + simpleDimension n ^ 2 := by
    change FusionCategory.globalFPDim ℂ C = _
    rw [category_globalFPDim ℂ e hu, simpleDimension_sq]
    change 2 + (n : ℝ) * simpleDimension n = _
    ring
  rw [categoricalDimOfIso_rankTwo h s x hx, hFP] at hq
  push_cast at hq
  exact spherical_of_canonical_fourthDual_and_quotient h hδ x hx hq

end CatLib.RankTwo
