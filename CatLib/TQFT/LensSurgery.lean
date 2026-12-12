module

public import CatLib.TQFT.SplitSurgery
public import CatLib.TQFT.TorusConvention
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Indicators.RegularUnit

/-!
# Lens surgery in a spherical Drinfeld center

For `Z(C)`, the signature correction is `1`. The standard unknot
presentation of `L(m,1)` thus computes a vacuum matrix coefficient of the
linear modular representation. In positive framing this is the regular
Frobenius–Schur indicator of `C` divided by `dim(C)`.

For the center trace formula see Ng and Schauenburg, *Frobenius–Schur
indicators and exponents of spherical categories*, §4. For the regular
indicator see Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular
categories*, §3. All surgery equalities here concern the indicated diagrams.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical MatrixGroups ComplexConjugate

namespace CatLib.RibbonStructure
open FusionCenter

/-- The higher Gauss sum of a complex ribbon fusion category agrees with
the zero-framed sum precisely at multiples of the twist level. All weights
`dᵢ² = ‖dᵢ‖²` are positive, so equality forces every `θᵢ^n` to be one. -/
theorem kirbyUnknot_eq_zero_framing_iff {B : Type*} [Category* B] [FusionCategory ℂ B]
    [BraidedCategory B] [Fintype (SimpleClass B)] (r : RibbonStructure B) (n : ℕ) :
    r.kirbyUnknot ℂ (n : ℤ) = r.kirbyUnknot ℂ 0 ↔ ribbonTwistLevel r ∣ n := by
  let w (i : SimpleClass B) := ‖ribbonSimpleDimension r i‖ ^ 2
  let z (i : SimpleClass B) := twistScalar ℂ r i ^ n
  have unit (i) : ‖z i‖ = 1 := by simp [z, norm_pow, ribbonTwist_norm_one]
  have pos (i) : 0 < w i := pow_pos (norm_pos_iff.mpr (ribbonDimension_ne_zero r i)) 2
  have weight (i) : ribbonSimpleDimensionOver ℂ r i ^ 2 = (w i : ℂ) := by
    simp only [w, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      ribbonSimpleDimension_real, ← sq]
    rfl
  rw [kirbyUnknot_eq_sum, kirbyUnknot_zero, ribbonTwistLevel_dvd_iff]
  simp only [zpow_natCast, weight]
  change (∑ i, z i * (w i : ℂ)) = ∑ i, (w i : ℂ) ↔ ∀ i, z i = 1
  refine ⟨fun h i => ?_, fun h => by simp [h]⟩
  have re : ∑ j, (z j).re * w j = ∑ j, w j := by
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re h
  have le (j) : (z j).re * w j ≤ w j := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans_eq (unit j)) (pos j).le
  have eq := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp re i (Finset.mem_univ i)
  have hr : (z i).re = 1 := mul_right_cancel₀ (pos i).ne' (eq.trans (one_mul _).symm)
  exact Complex.ext hr (Complex.abs_re_eq_norm.mp (by rw [hr, abs_one, unit]))

end CatLib.RibbonStructure

namespace CatLib.TQFT.LinkDiagram
open FusionCenter CongruenceProjection
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Center C))] (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "L" => SimpleClass (Center C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "v" => fusionUnitClass (C := Center C) ℂ

/-- The canonical surgery rank of `Z(C)` is `D = dim(C)`, viewed as a unit. -/
def centerSurgeryRank : ℂˣ := Units.mk0 _ (sphericalGlobalDimension_ne_zero p hs)

local notation "D" => centerSurgeryRank p hs

/-- The rank satisfies `D² = dim(Z(C))` for the induced ribbon structure. -/
theorem centerSurgeryRank_sq :
    letI := FusionCategory.center ℂ C
    (D : ℂ) ^ 2 = ∑ i : L, ribbonSimpleDimensionOver ℂ R i ^ 2 := by
  let := FusionCategory.center ℂ C
  exact (center_ribbon_globalDimension_square p R (centerBraidingTwist_induced p)
    (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)).symm

/-- The Gauss sum of the center is `D`, so its surgery correction `D / p+` is trivial. -/
theorem centerSurgeryCorrection :
    letI := FusionCategory.center ℂ C
    RibbonStructure.surgeryCorrection ℂ R (centerRibbon_isModular p hs) D = 1 := by
  let := FusionCategory.center ℂ C
  apply div_eq_one.mpr
  apply Units.ext
  rw [Units.val_mk0, RibbonStructure.kirbyUnknot_one]
  exact (centerGaussSum_eq_dimension p hs R (centerBraidingTwist_induced p)).symm

/-- The `Z(C)`-colored `m`-framed surgery diagram, with its canonical normalization. -/
def centerLens (m : ℤ) : ℂ :=
  letI := FusionCategory.center ℂ C
  lens ℂ R D 1 m

/-- With the canonical ribbon structure, `Z(L(0,1)) = 1`. -/
@[simp] theorem centerLens_zero : centerLens p hs 0 = 1 := by
  let := FusionCategory.center ℂ C
  exact lens_zero ℂ R D 1 (centerSurgeryRank_sq p hs)

/-- Positive unit framing gives `Z(S³) = 1 / dim(C)`. -/
@[simp] theorem centerLens_one : centerLens p hs 1 = (D : ℂ)⁻¹ := by
  let := FusionCategory.center ℂ C
  unfold centerLens
  rw [← centerSurgeryCorrection p hs, lens_one]

/-- Negative unit framing gives the same value `1 / dim(C)`. -/
@[simp] theorem centerLens_neg_one : centerLens p hs (-1) = (D : ℂ)⁻¹ := by
  let := FusionCategory.center ℂ C
  unfold centerLens
  rw [← centerSurgeryCorrection p hs, lens_neg_one ℂ R D _ (centerSurgeryRank_sq p hs)]

/-- The `SL(2,ℤ)` word `S T^(−m) S` acting on the vacuum computes lens surgery. -/
theorem centerLens_modularWord (m : ℤ) :
    letI := FusionCategory.center ℂ C
    centerLens p hs m =
      centerModularRepresentation p hs R (centerBraidingTwist_induced p)
        (ModularGroup.S * ModularGroup.T ^ (-m) * ModularGroup.S) (basisVector v) v := by
  let := FusionCategory.center ℂ C
  let ρ := centerModularRepresentation p hs R (centerBraidingTwist_induced p)
  let μ := (coordinateMatrix.comp ρ).toHomUnits
  obtain ⟨s,t⟩ := (exists_center_modular_representation p hs R (centerBraidingTwist_induced p)).choose_spec
  have cs : (μ ModularGroup.S).val = centerNormalizedS p R := by
    ext i j
    change coordinateMatrix (ρ ModularGroup.S) i j = (R).sMatrix ℂ i j / (D : ℂ)
    rw [coordinateMatrix_apply, (R).sMatrix_comm ℂ i j]
    exact s j i
  have ct : μ ModularGroup.T = ribbonTranslationGLOver ℂ R := by
    apply Units.ext
    ext i j
    change coordinateMatrix (ρ ModularGroup.T) i j =
      Matrix.diagonal (fun a => (twistScalar ℂ R a)⁻¹) i j
    rw [coordinateMatrix_apply, show ρ ModularGroup.T (basisVector j) i =
      (twistScalar ℂ R i)⁻¹ * basisVector j i from t _ _]
    by_cases h : i = j <;> simp [h, basisVector]
  rw [← coordinateMatrix_apply]
  change lens ℂ R D 1 m = (μ (ModularGroup.S * ModularGroup.T ^ (-m) * ModularGroup.S)).val v v
  rw [map_mul, map_mul, map_zpow, ct, Units.val_mul, Units.val_mul, cs, lens_vacuum,
    one_zpow, Units.val_one, mul_one]
  rfl

/-- A lens value is a coefficient between unit vectors, hence `‖Z(L(m,1))‖ ≤ 1`. -/
theorem centerLens_norm_le_one (m : ℤ) : ‖centerLens p hs m‖ ≤ 1 := by
  let := FusionCategory.center ℂ C
  rw [centerLens_modularWord]
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  simp [basisVector]

/-- Mirroring the unknot changes `m` to `−m` and conjugates the center value. -/
theorem centerLens_neg (m : ℤ) : centerLens p hs (-m) = conj (centerLens p hs m) := by
  let := FusionCategory.center ℂ C
  have real : conj (D : ℂ) = (D : ℂ) := by
    change conj (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) = _
    simp only [map_sum, map_pow, sphericalDimension_real p hs]
    rfl
  have realDim (i : L) :
      conj (ribbonSimpleDimensionOver ℂ R i) = ribbonSimpleDimensionOver ℂ R i :=
    ribbonSimpleDimension_real R i
  have twist (i : L) : twistScalar ℂ R i ^ (-m) = conj (twistScalar ℂ R i ^ m) := by
    rw [zpow_neg, Complex.inv_eq_conj (by simp [norm_zpow, ribbonTwist_norm_one])]
  simp only [centerLens, lens_eq_sum, one_zpow, Units.val_one, mul_one, map_div₀, map_pow,
    real, map_sum, map_mul, realDim, twist]

/-- For `q = n+1`, `Z(L(q,1)) = ν_q(C) / dim(C)`, where `ν_q` is a weighted sum
of traces of the actual cyclic rotation maps on invariant tensors in `C`. -/
theorem centerLens_eq_regularIndicator (n : ℕ) :
    centerLens p hs ((n + 1 : ℕ) : ℤ) = regularIndicator p n / (D : ℂ) := by
  let := FusionCategory.center ℂ C
  unfold centerLens
  rw [lens_vacuum_sum, one_zpow, Units.val_one, mul_one,
    regularIndicator_vacuum p hs R (centerBraidingTwist_induced p),
    centerSurgeryRank, Units.val_mk0, mul_div_cancel_left₀ _ (sphericalGlobalDimension_ne_zero p hs)]
  simp only [zpow_natCast]
  rfl

/-- The surgery sequence is periodic in the integral framing with period `FSexp(C)`. -/
theorem centerLens_periodic :
    letI := FusionCategory.center ℂ C
    Function.Periodic (centerLens p hs) (frobeniusSchurExponent p hs : ℤ) := by
  let := FusionCategory.center ℂ C
  intro m
  have level := (ribbonTwistLevel_dvd_iff R _).mp (dvd_refl _)
  change lens ℂ R D 1 (m + (ribbonTwistLevel R : ℤ)) = lens ℂ R D 1 m
  simp only [lens_eq_sum, one_zpow, Units.val_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_add₀ (show twistScalar ℂ R i ≠ 0 from (Vafa.twistUnit ℂ R i).ne_zero),
    zpow_natCast, level, mul_one]

/-- The return of the lens value to `1` detects exactly the multiples of `FSexp(C)`. -/
theorem centerLens_eq_one_iff (n : ℕ) :
    letI := FusionCategory.center ℂ C
    centerLens p hs (n : ℤ) = 1 ↔ frobeniusSchurExponent p hs ∣ n := by
  let := FusionCategory.center ℂ C
  change lens ℂ R D 1 n = 1 ↔ ribbonTwistLevel R ∣ n
  rw [← RibbonStructure.kirbyUnknot_eq_zero_framing_iff, RibbonStructure.kirbyUnknot_zero,
    RibbonStructure.kirbyUnknot_eq_sum, lens_eq_sum, one_zpow, Units.val_one, mul_one,
    div_eq_one_iff_eq (pow_ne_zero 2 (D).ne_zero), centerSurgeryRank_sq p hs]

/-- In particular `FSexp(C)` is the least positive period of these surgery values. -/
theorem centerLens_periodic_iff (n : ℕ) :
    letI := FusionCategory.center ℂ C
    Function.Periodic (centerLens p hs) (n : ℤ) ↔ frobeniusSchurExponent p hs ∣ n := by
  let := FusionCategory.center ℂ C
  constructor
  · intro h
    apply (centerLens_eq_one_iff p hs n).mp
    simpa only [zero_add, centerLens_zero] using h 0
  · rintro ⟨q, rfl⟩
    rw [Nat.cast_mul, mul_comm]
    exact (centerLens_periodic p hs).nat_mul q

/-- At a positive framing coprime to `FSexp(C)`, the value is a Galois conjugate
of the empty surgery value `dim(C)⁻¹`. -/
theorem centerLens_coprime (n : ℕ)
    (co : letI := FusionCategory.center ℂ C
          (n + 1).Coprime (frobeniusSchurExponent p hs)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, centerLens p hs ((n + 1 : ℕ) : ℤ) = (σ (D : ℂ))⁻¹ := by
  let := FusionCategory.center ℂ C
  obtain ⟨σ, h⟩ := regularIndicator_galois_ratio p hs R (centerBraidingTwist_induced p) n co
  refine ⟨σ, ?_⟩
  rw [centerLens_eq_regularIndicator, h]
  change (D : ℂ) / σ (D : ℂ) / (D : ℂ) = _
  rw [div_right_comm, div_self (D).ne_zero, one_div]

end CatLib.TQFT.LinkDiagram
