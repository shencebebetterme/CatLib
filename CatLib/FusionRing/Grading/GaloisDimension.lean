/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:12:26 +08:00
-/
module

public import CatLib.FusionRing.Dimension.DimensionGalois
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A faithful dimension grading for every fusion ring

Gannon–Schopieray, arXiv:1912.12260, Proposition 1.8.
The canonical degrees are sign characters of Gal(K₁/K₀). They separate
automorphisms, so their subgroup is the entire character group. A
noncanonical self-duality gives a grading by the Galois group itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped Classical
variable {I A : Type*} [Ring A] [Fintype I] (B : BasedRingData I A) (hu : B.IsUnital)
local notation "G" => B.DimensionGal
local notation "v" => B.dimensionValue

/-- The relative sign of the ith dimension under a Galois automorphism. -/
def dimensionSign (hu : B.IsUnital) (i : I) : G →* ℂˣ where
  toFun σ := Units.mk0 ((σ ((v) i)).val / ((v) i).val)
    (div_ne_zero ((map_ne_zero B.simpleFPField.val).mpr
      ((map_ne_zero σ).mpr (B.dimensionValue_ne_zero hu i)))
      ((map_ne_zero B.simpleFPField.val).mpr (B.dimensionValue_ne_zero hu i)))
  map_one' := by
    apply Units.ext
    exact div_self ((map_ne_zero B.simpleFPField.val).mpr (B.dimensionValue_ne_zero hu i))
  map_mul' σ τ := by
    apply Units.ext
    change (σ (τ ((v) i))).val / ((v) i).val = (σ ((v) i)).val / ((v) i).val *
      ((τ ((v) i)).val / ((v) i).val)
    have ne : ((v) i).val ≠ 0 :=
      (map_ne_zero B.simpleFPField.val).mpr (B.dimensionValue_ne_zero hu i)
    rcases B.dimensionGal_sign hu τ i with e | e
    · rw [e, div_self ne, mul_one]
    · rw [e, map_neg]
      change -(σ ((v) i)).val / _ = _ * (-((v) i).val / _)
      rw [neg_div, neg_div, div_self ne, mul_neg_one]

theorem dimensionSign_apply (i : I) (σ : G) :
    (B.dimensionSign hu i σ : ℂ) = (σ ((v) i)).val / ((v) i).val := rfl

theorem dimensionSign_eq_one_iff (i : I) (σ : G) :
    B.dimensionSign hu i σ = 1 ↔ σ ((v) i) = (v) i := by
  rw [← Units.val_inj, dimensionSign_apply, Units.val_one, div_eq_one_iff_eq]
  · exact Subtype.val_inj
  · exact (map_ne_zero B.simpleFPField.val).mpr (B.dimensionValue_ne_zero hu i)

/-- Multiplicativity of the signs follows from dᵢ dⱼ dₗ ∈ K₀
whenever the lth coefficient of the product is nonzero. -/
def signGrading (hu : B.IsUnital) : B.toPositiveBasis.Grading (G →* ℂˣ) where
  degree := B.dimensionSign hu
  mul_degree i j l h := by
    have fixed (σ : G) : σ ((v) i * (v) j / (v) l) = (v) i * (v) j / (v) l := by
      have ne := B.dimensionValue_ne_zero hu l
      rw [show (v) i * (v) j / (v) l = (v) i * (v) j * (v) l / (v) l ^ 2 by field_simp]
      rw [map_div₀, B.dimensionGal_fixed σ (x := (v) i * (v) j * (v) l)
        (B.triple_mem_globalFPField hu h), B.dimensionGal_fixed σ (x := (v) l ^ 2)
        (B.fpDim_sq_mem_globalFPField hu l)]
    ext σ
    rw [MonoidHom.mul_apply, Units.val_mul, dimensionSign_apply, dimensionSign_apply,
      dimensionSign_apply]
    change B.simpleFPField.val (σ ((v) l) / (v) l) =
      B.simpleFPField.val ((σ ((v) i) / (v) i) * (σ ((v) j) / (v) j))
    apply congrArg
    have q := fixed σ
    rw [map_div₀, map_mul] at q
    have ni := B.dimensionValue_ne_zero hu i
    have nj := B.dimensionValue_ne_zero hu j
    have nl := B.dimensionValue_ne_zero hu l
    have ns := (map_ne_zero σ).mpr nl
    field_simp at q ⊢
    linear_combination -q

omit [Fintype I] in
private theorem faithful_of_separates {H : Type*} [CommGroup H] [Finite H]
    (δ : B.toPositiveBasis.Grading (H →* ℂˣ)) (sep : ∀ g, (∀ i, δ.degree i g = 1) → g = 1)
    (unit : B.IsUnital) : δ.IsFaithful B.toPositiveBasis := by
  let L := δ.lift B.toPositiveBasis
  let dual := CommGroup.subgroupOrderIsoSubgroupMonoidHom H ℂ
  have ann : dual.symm (OrderDual.toDual L.range) = ⊥ := by
    apply bot_unique
    intro g hg
    have fixed := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ L.range g).mp hg
    exact sep g (fun i => fixed _ ⟨B.universalGrading.degree i, δ.lift_degree _ i⟩)
  have top : L.range = ⊤ := by
    have e := congrArg dual ann
    rw [dual.apply_symm_apply, map_bot] at e
    exact e
  intro ψ
  obtain ⟨g, rfl⟩ := MonoidHom.range_eq_top.mp top ψ
  obtain ⟨i, rfl⟩ := B.universalGrading_faithful unit g
  exact ⟨i, (δ.lift_degree _ i).symm⟩

/-- The Galois group is commutative since it has exponent dividing two. -/
@[instance_reducible] def dimensionGalCommGroup (hu : B.IsUnital) : CommGroup G := by
  have inv (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← sq, B.dimensionGal_sq hu])
  exact { (inferInstance : Group G) with
    mul_comm := fun x y => by rw [← inv (x * y), mul_inv_rev, inv, inv] }

theorem sign_eq_one_iff_mem (i : I) :
    B.dimensionSign hu i = 1 ↔ (B.fpDim (B.basis i) : ℂ) ∈ B.globalFPField := by
  let := B.simpleFPField_finite hu
  let := Module.Finite.of_restrictScalars_finite ℚ B.dimensionBase B.simpleFPField
  let := B.dimension_isGalois hu
  constructor
  · intro e
    have fixed (σ : G) : σ ((v) i) = (v) i :=
      (B.dimensionSign_eq_one_iff hu i σ).mp (by rw [e]; rfl)
    obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((v) i)).mpr fixed
    apply (IntermediateField.mem_restrict B.globalFPField_le ((v) i)).mp
    rw [← hx]
    exact x.property
  · intro hi
    exact MonoidHom.ext fun σ => (B.dimensionSign_eq_one_iff hu i σ).mpr (B.dimensionGal_fixed σ hi)

/-- Every character of the relative Galois group occurs as a degree. -/
theorem signGrading_faithful : (B.signGrading hu).IsFaithful B.toPositiveBasis := by
  let := B.simpleFPField_finite hu
  let := Module.Finite.of_restrictScalars_finite ℚ B.dimensionBase B.simpleFPField
  let := B.dimensionGalCommGroup hu
  apply B.faithful_of_separates _ _ hu
  intro σ h
  exact B.dimensionGal_ext fun i => (B.dimensionSign_eq_one_iff hu i σ).mp (h i)

include hu in
/-- Proposition 1.8. A faithful grading by the elementary abelian
Galois group, using a choice of self-duality. -/
theorem exists_galois_dimension_grading :
    ∃ δ : B.toPositiveBasis.Grading G, δ.IsFaithful B.toPositiveBasis ∧
      ∀ i, δ.degree i = 1 ↔ (B.fpDim (B.basis i) : ℂ) ∈ B.globalFPField := by
  let := B.simpleFPField_finite hu
  let := Module.Finite.of_restrictScalars_finite ℚ B.dimensionBase B.simpleFPField
  let := B.dimensionGalCommGroup hu
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ
  let δ := B.signGrading hu
  refine ⟨⟨e ∘ δ.degree, fun i j l h => by simp only [Function.comp_apply, δ.mul_degree i j l h,
    map_mul]⟩, e.surjective.comp (B.signGrading_faithful hu), ?_⟩
  intro i
  rw [← B.sign_eq_one_iff_mem hu i]
  exact map_eq_one_iff e e.injective

include hu in
/-- Proposition 1.9. The relative degree divides two for cyclic universal group. -/
theorem dimension_degree_dvd_two (cyc : IsCyclic B.UniversalGradingGroup) :
    Module.finrank B.dimensionBase B.simpleFPField ∣ 2 := by
  let := B.simpleFPField_finite hu
  let := Module.Finite.of_restrictScalars_finite ℚ B.dimensionBase B.simpleFPField
  let := B.dimension_isGalois hu
  obtain ⟨δ, hf, _⟩ := B.exists_galois_dimension_grading hu
  have c := isCyclic_of_surjective _ (δ.lift_surjective B.toPositiveBasis hf)
  obtain ⟨σ, hσ⟩ := isCyclic_iff_exists_zpowers_eq_top.mp c
  rw [← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_zpowers_eq_top hσ]
  exact orderOf_dvd_of_pow_eq_one (B.dimensionGal_sq hu σ)

include hu in
/-- No dimension field extension is needed for odd universal group. -/
theorem globalFPField_eq_of_odd (odd : Odd (Nat.card B.UniversalGradingGroup)) :
    B.globalFPField = B.simpleFPField := by
  obtain ⟨δ, _, neutral⟩ := B.exists_galois_dimension_grading hu
  apply le_antisymm B.globalFPField_le
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  apply (neutral i).mp
  have h : δ.degree i ^ Nat.card B.UniversalGradingGroup = 1 := by
    rw [← δ.lift_degree B.toPositiveBasis i, ← map_pow, pow_card_eq_one', map_one]
  have two := orderOf_dvd_of_pow_eq_one (B.dimensionGal_sq hu (δ.degree i))
  have one := Nat.dvd_gcd two (orderOf_dvd_of_pow_eq_one h)
  rw [odd.coprime_two_left.gcd_eq_one] at one
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one one)

end CatLib.BasedRingData
