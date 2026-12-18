/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:25:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitPerron
public import CatLib.FusionCategory.Frobenius.RankThreeOrbitArithmetic
public import CatLib.Classification.RankThree.Codegrees.CodegreeConjugacy
public import CatLib.FusionCategory.GoodReduction.Dimension

/-! # Rank-three stages in the adjoint tower

The rank-three classification applies to the acting subcategory, independently
of the rank and pivotal structure of the surrounding category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

open RankThree
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace Perron

theorem rankThreeConjugate (hr : Fintype.card I = 3) :
    ∃ σ : ℂ ≃+* ℂ, ∀ i : I, σ (d i ^ 2) = (f i : ℂ)^2 := by
  let s := simpleDoubleDualIso (C := C) ℂ
  by_cases hw : IsWeaklyIntegralFusion (C := C) ℂ
  · refine ⟨RingEquiv.refl ℂ,fun i => ?_⟩
    rw [← norm_eq C s]
    exact squaredNorm_eq_fpDim_sq (pseudoUnitary_of_weaklyIntegral hw) (s i)
  let l := (Fintype.equivFinOfCardEq hr).symm
  let e := (Equiv.swap 0 (l.symm (fusionUnitClass ℂ))).trans l
  have he : e 0 = fusionUnitClass ℂ := by simp [e]
  obtain ⟨p,hp⟩ := category_admits_spherical hr
  rcases category_normal_form e he with t | ⟨P,t⟩
  · exact (hw ((weaklyIntegral_classification_iff e he).mpr
      (.inl ⟨Equiv.refl _,fun i j k => by rw [t]; rfl⟩))).elim
  obtain ⟨σ,hσ⟩ := conjugate_spherical_to_FP p hp P e he t
    (fun q => hw ((RankThree.rational_globalFPDim_iff_weaklyIntegral hr).mp q))
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [← norm_eq C s,squaredNorm_eq_pivotal_sq p hp,map_pow,hσ,f,
    ← categoryTable_fpDim ℂ e,t,P.dimension_character.fpDim_eq]

variable (E : ClosedSimpleClasses ℂ C) [Fintype (SimpleClass E.Category)]

theorem subcategory_conjugate (hr : Fintype.card (SimpleClass E.Category) = 3) :
    ∃ σ : ℂ ≃+* ℂ, ∀ i : I, E.mem i → σ (d i ^ 2) = (f i : ℂ)^2 := by
  obtain ⟨σ,hσ⟩ := rankThreeConjugate hr
  refine ⟨σ,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := E.simpleEquiv.surjective ⟨i,hi⟩
  let F : E.Category ⥤ C := E.property.ι
  let e : i.rep ≅ F.obj j.rep := by
    have t := E.underlyingRepIso j
    rw [hj] at t
    exact t
  let : Simple (F.obj j.rep) := E.simple_underlying j.rep
  let u := simpleDoubleDualIso (C := E.Category) ℂ j
  let v := e.symm ≪≫ simpleDoubleDualIso ℂ i ≪≫ (doubleDual C).mapIso e
  rw [← norm_eq C (simpleDoubleDualIso ℂ),squaredNormOfIso_congr ℂ e _ v,
    squaredNormOfIso_map ℂ F u,norm_eq E.Category,hσ,f,f,fusionFPDim_iso ℂ e,
    fusionFPDim_map ℂ F (fun X Y => Iso.refl _) (Iso.refl _)]


/-- The action on an arbitrary ambient simple is a nonnegative matrix
representation, hence satisfies the necessary diagonal inequalities. -/
theorem subcategory_arithmetic (hr : Fintype.card (SimpleClass E.Category) = 3)
    (x : I) : IsIntegral ℤ (mass f {i | E.mem i} ^ 2 /
      partialDimension {i | E.mem i} x x) := by
  obtain ⟨a,e,he⟩ := rankThreePresentation hr
  have unit : e 0 = fusionUnitClass ℂ := by
    have h := (categoryTable_laws ℂ e).1 0 0
    rw [he,(table_laws a).2.1] at h
    by_contra ne
    simp [Equiv.symm_apply_eq,Ne.symm ne] at h
  let t := e.trans E.simpleEquiv
  let b (i : Fin 3) : I := (t i).1
  have zero : b 0 = fusionUnitClass ℂ := by
    change (E.simpleEquiv (e 0)).1 = _
    rw [unit,E.unit_label]
  let T := univ.filter E.mem
  have sum (v : I → ℝ) : ∑ i ∈ T, v i = ∑ i, v (b i) :=
    (sum_subtype T (by simp [T] : ∀ i, i ∈ T ↔ E.mem i) v).trans
      (t.sum_comp (fun i => v i.1)).symm
  have restrict (i j : Fin 3) (v : I → ℝ) :
      ∑ k, N (b i) (b j) k * v k = ∑ k, (table a i j k : ℝ) * v (b k) := by
    rw [← sum_subset (subset_univ T) (f := fun k => N (b i) (b j) k * v k) (by
      intro k _ hk
      have z : N (b i) (b j) k = 0 := by
        by_contra ne
        exact hk (mem_filter.mpr ⟨mem_univ _,(closed_labels E).mul (t i).2 (t j).2
          ((occurs _ _ _).mpr ne)⟩)
      rw [z,zero_mul]),sum,← he]
    exact sum_congr rfl fun k _ => by rw [categoryTable,E.multiplicity]; rfl
  let m (i : Fin 3) := fusionMultiplicity ℂ (b i).rep x.rep x.rep
  have base : m 0 = 1 := by
    have h := congrArg (fun M : Matrix I I ℤ => M x x) (simpleFusionMatrix_unit (C := C) ℂ)
    simp only [Matrix.one_apply_eq] at h
    unfold m
    rw [zero]
    exact_mod_cast (show (fusionMultiplicity ℂ (fusionUnitClass ℂ).rep x.rep x.rep : ℤ) = 1 from h)
  rw [mass,partialDimension]
  change IsIntegral ℤ ((∑ i ∈ T, f i ^ 2)^2 / ∑ i ∈ T, f i * N i x x)
  rw [sum,sum]
  refine rankThreeArithmetic a (fun i => f (b i)) m (fun i => pos _) (fun i =>
    fusionFPDim_isIntegral ℂ _) ?_ base (fun i j => (row _ _).symm.trans (restrict i j f)) ?_
  · rw [zero,f,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  intro i
  have le : N (b i) x x ^ 2 ≤ ∑ k, (table a i i k : ℝ) * N (b k) x x := by
    rw [← restrict i i (fun k => N k x x),assoc,sq]
    exact single_le_sum (f := fun k => N (b i) x k * N (b i) k x)
      (fun _ _ => mul_nonneg (nonneg ..) (nonneg ..)) (mem_univ x)
  unfold N at le
  unfold m
  exact_mod_cast le

end Perron

/-- The unit orbit at any stage can have rank three even when the other
orbits are nonconstant. All their simple quotients are integral. -/
theorem divisibility_of_rank_three_stage {n : ℕ}
    (rank : (univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card = 3) :
    Divisibility C := by
  rw [unit_piece] at rank
  let T := (B).upperCentralSeries n
  let E := ClosedSimpleClasses.generated ℂ T
  have eq : T = {i | E.mem i} := Set.Subset.antisymm
    (fun _ hi => BasedRingData.Generated.of_mem hi)
    ((B).generated_subset (closed_stage (B) n) (Set.Subset.refl _))
  let := SimpleClass.fintype ℂ E.Category
  have hr : Fintype.card (SimpleClass E.Category) = 3 := by
    rw [Fintype.card_congr E.simpleEquiv,Fintype.card_subtype]
    change (univ.filter (· ∈ T)).card = 3 at rank
    rw [eq] at rank
    exact rank
  obtain ⟨σ,hσ⟩ := Perron.subcategory_conjugate E hr
  intro s X _ u
  let x := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s x) u]
  apply Perron.of_partial_dimension n σ _ s x
  · rw [show (B).upperCentralSeries n = _ from eq]
    exact Perron.subcategory_arithmetic E hr x
  · rw [show (B).upperCentralSeries n = _ from eq]
    exact hσ

end CatLib.Frobenius.Tower
