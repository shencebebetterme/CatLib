/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:55:15 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.FusionCategory.Sphericalization.GaloisTwistMeasure

/-! # The positive twist measure at full dimension-field degree

Dual pairs have the same intrinsic simple dimension. Thus the number of
duality orbits, rather than the rank alone, bounds the field degree. At
full rank the simple objects are self-dual, and the intrinsic field gives
the positive twist measure without assuming a self-duality or Galois structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter IntermediateField
open scoped Classical CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid SelfDualSphericalization.coverFusionCategory
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- One representative per duality orbit suffices in the dimension-field bound. -/
theorem dimensionField_degree_le_dual_representatives (s : Finset (SimpleClass C))
    (cover : ∀ i, i∈s ∨ fusionDualClass ℂ i ∈ s) : Module.finrank ℚ (dimensionField C) ≤ s.card := by
  let d := simpleDimension C
  have image : Set.range d = (s.image d : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      rcases cover i with h|h
      · exact Finset.mem_image.mpr ⟨i,h,rfl⟩
      · exact Finset.mem_image.mpr ⟨_,h,simpleDimension_dual C i⟩
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact ⟨i,hi⟩
  change Module.finrank ℚ (dimensionField C).toSubalgebra.toSubmodule ≤ _
  rw [dimensionField_span,show Set.range (simpleDimension C) = _ from image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- At full degree every simple object is self-dual. -/
theorem selfDualSimples_of_full_degree (full : Module.finrank ℚ (dimensionField C) = Fintype.card (SimpleClass C)) :
    SelfDualSphericalization.SelfDualSimples C := by
  intro i
  have same : fusionDualClass ℂ i = i := by
    by_contra ne
    let s := Finset.univ.erase i
    have bound := dimensionField_degree_le_dual_representatives C s fun j => by
      by_cases h : j=i
      · subst j
        exact Or.inr (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
      · exact Or.inl (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    have lt : s.card < Fintype.card (SimpleClass C) := Finset.card_erase_lt_of_mem (Finset.mem_univ i)
    omega
  exact ⟨(eqToIso (congrArg SimpleClass.rep same)).symm ≪≫
    @SimpleClass.repOfIso _ _ _ (i.repᘁ : C) (simple_rightDual ℂ i.rep)⟩

/-- For self-dual simples the two choices of sphericalization generate the
same field. Their chosen dimensions can differ by a sign on each simple. -/
theorem signedDimensionField_eq_intrinsic (sd : SelfDualSphericalization.SelfDualSimples C) :
    SelfDualSphericalization.signedDimensionField sd = dimensionField C := by
  let f := SelfDualSphericalization.positiveLiftDimension sd
  let d := simpleDimension C
  have square (i : SimpleClass C) : f i ^ 2 = d i ^ 2 := by
    let e := (sd i).some
    have eq := squaredNormOfIso_independent ℂ (selfDualLift e) (BalancedCover.comparison.app i.rep)
    rw [squaredNorm_selfDualLift,squaredNorm_of_balanced ℂ (BalancedCover.balanced_simple i.rep)] at eq
    change quantumDimension ℂ ((SelfDualSphericalization.comparison sd).hom.app i.rep)^2 = _
    rw [SelfDualSphericalization.comparison_simple sd i.rep e]
    exact eq
  have incl (x y : SimpleClass C → ℂ) (h : ∀ i, x i ^ 2 = y i ^ 2) :
      adjoin ℚ (Set.range x) ≤ adjoin ℚ (Set.range y) := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have mem := subset_adjoin ℚ (Set.range y) (Set.mem_range_self i)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h i) with eq|eq
    · exact eq ▸ mem
    · exact eq ▸ (adjoin ℚ (Set.range y)).neg_mem mem
  exact le_antisymm (incl f d square) (incl d f fun i => (square i).symm)

/-- With degree equal to rank the Galois-averaged positive measure has mass
equal to the rank. At disjoint positive orders its moments alternate between
one and one half. Both self-duality and abelianity follow from the intrinsic data. -/
theorem positive_twist_measure_of_full_degree
    (full : Module.finrank ℚ (dimensionField C) = Fintype.card (SimpleClass C)) :
    ∃ n : ℕ, ∃ w : Fin n → ℝ, ∃ z : Fin n → ℂ,
      (∀ i, 0 ≤ w i) ∧ (∀ i, IsOfFinOrder (z i)) ∧ (∑ i, w i) = Fintype.card (SimpleClass C) ∧
        ∀ k, 0 < k → dimensionField C ⊓ indicatorValueField ℂ k = ⊥ →
          (∑ i, w i*(z i^k).re) = if Even k then 1 else 1/2 := by
  let sd := selfDualSimples_of_full_degree C full
  let A := SelfDualSphericalization.Cover sd
  let := SelfDualSphericalization.coverFusionCategory sd
  let := Fintype.ofEquiv (Bool × SimpleClass C) (SelfDualSphericalization.simpleClasses sd)
  let := FusionCategory.center ℂ A
  let : Finite (SimpleClass (Center A)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center A))
  have field := signedDimensionField_eq_intrinsic C sd
  let := dimensionField_isAbelianGalois C
  let : IsGalois ℚ (SelfDualSphericalization.signedDimensionField sd) := field ▸ inferInstance
  obtain ⟨m,w,z,nn,roots,mass,_,moments⟩ := SelfDualSphericalization.positive_galois_twist_measure sd (field ▸ full)
  let e := (Fintype.equivFin (Fin m × SimpleClass (Center A))).symm
  refine ⟨_,w ∘ e,z ∘ e,fun i => nn _,fun i => roots _,(e.sum_comp w).trans mass,fun k hk dis => ?_⟩
  exact (e.sum_comp (fun i => w i * (z i^k).re)).trans (moments k hk (field ▸ dis))

end CatLib.IntrinsicSphericalization
