/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Descent
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Spectrum
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.PrincipalBased
public import CatLib.FusionCategory.Center.Verlinde
public import CatLib.Modular.RibbonTwistLevel

/-! # The modular constraints in a positive realization of the exceptional ring -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] centerRigid fusionCategory_center
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (e : Fin 7 ≃ SimpleClass C)
    (unit : e 0 = fusionUnitClass ℂ)
    (rules : categoryTable ℂ e = HeckeCenter.Exceptional.based)
    (dims : Row.r2.Realizes e)

local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ R
local notation "L" => SimpleClass (Center C)
local notation "vac" => (fusionUnitClass (C := Center C) ℂ)
local notation "S₀" => sphericalS p hs

/-- The two Gram identities and the two vacuum identities for the
restriction functor of the given center. -/
def data : Data L := by
  let := SimpleClass.fintype ℂ C
  refine {
    u := vac
    r := fun i j => coeff i (e j)
    S := S₀
    gram := ?_
    symm := fun i j => congrArg (· / _) (sMatrix_swap R i j)
    orth := ?_
    spec := ?_
    unit := ?_
    fixed := ?_ }
  · intro i j
    have h := induction_gram_numbered e i j
    rw [rules] at h
    rw [← gram_based,FusionTable.restrictionGram,Matrix.of_apply]
    exact h
  · intro i j
    have a := congrArg (fun B : Matrix L L ℂ => B i j)
      (centerNormalizedS_unitary p hs R (centerBraidingTwist_induced p))
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Complex.star_def] at a
    exact a
  · intro i j
    have h := Restriction.spectrum p hs R (centerBraidingTwist_induced p) i j
    rw [← e.sum_comp] at h
    rw [unit]
    exact h
  · intro i
    have h := FusionTable.restrictionCoeff_centerUnit ℂ e i
    refine h.trans ?_
    simp [← unit]
  · intro i
    rw [unit]
    exact Restriction.s_fixed p hs R (centerBraidingTwist_induced p) i

variable (pos : ∀ i : SimpleClass C, ∃ d : ℝ, 0 < d ∧ pivotalDimension ℂ p i.rep = d)

omit [Fintype (SimpleClass (Center C))] in
include pos dims in
theorem normalization : S₀ vac vac = W 0 0 := by
  let := SimpleClass.fintype ℂ C
  have dim : (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) = value 0 := by
    rw [← e.sum_comp]
    change ∀ i : Fin 7, fusionFPDim ℂ (e i).rep = Row.r2.dim i at dims
    simp only [p.dimension_eq_fpDim_of_positive pos,dims,← Complex.ofReal_pow,
      ← Complex.ofReal_sum]
    erw [Row.global_dimension .r2]
    change _ = 300 + 480 * (φ : ℂ)
    unfold Real.goldenRatio
    push_cast
    ring
  have eq := Restriction.vacuum_entry p R vac
  dsimp only at eq
  rw [ribbonTrace_id_eq_ribbonSimpleDimension] at eq
  change centerNormalizedS p R vac vac = _
  have hv : ribbonSimpleDimension R vac = 1 := by
    let := FusionCategory.ofExisting ℂ (Center C)
    exact ribbonDimension_vacuum_over (C := Center C) ℂ R
  rw [eq,hv,dim,div_eq_iff (value_ne 0),mul_comm,vacuum_value]
  norm_num [weights]

/-- All modular and rotation identities used in the census, on the
actual simple objects of the Drinfeld center. -/
def modal : Modal L := by
  let := SimpleClass.fintype ℂ C
  let d := data p hs e unit rules
  refine {
    toData := d
    t := T
    uq := normalization p hs e dims pos
    nz := ?_
    finite := ⟨_,ribbonTwistLevel_pos R,(ribbonTwistLevel_dvd_iff R _).mp dvd_rfl⟩
    fixed_t := ?_
    braid := ?_
    integral := ?_
    verlinde := ?_
    gal := ?_
    first := ?_
    second := second p hs e unit rules
    third := third p hs e unit rules
    descent := center_descent p hs e rules d (fun _ => rfl) (fun _ _ => rfl) }
  · intro i
    change centerNormalizedS p R vac i ≠ 0
    rw [Restriction.vacuum_entry]
    dsimp only
    rw [ribbonTrace_id_eq_ribbonSimpleDimension]
    exact div_ne_zero (ribbonSimpleDimension_ne_zero R i) (sphericalGlobalDimension_ne_zero p hs)
  · intro i ne
    change coeff i (e 0) ≠ 0 at ne
    rw [unit] at ne
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr ne : (vacuum i : ℂ) ≠ 0)
    rw [one_mul]
    exact Restriction.twist_fixed p R (centerBraidingTwist_induced p) i
  · intro i j
    have a := congrArg (fun B : Matrix L L ℂ => B i j)
      (centerNormalizedS_twistRelation p hs R (centerBraidingTwist_induced p))
    rw [Matrix.mul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul] at a
    simp only [Matrix.mul_diagonal] at a
    exact a
  · intro i j
    let := FusionCategory.ofExisting ℂ (Center C)
    have a := grothendieck_character_isIntegral (hopfLinkCharacter R i)
      (GrothendieckRing.of j.rep)
    rw [hopfLinkCharacter_simple] at a
    change IsIntegral ℤ (centerNormalizedS p R i j / centerNormalizedS p R vac i)
    simp only [centerNormalizedS,Matrix.of_apply,ModularDimension.sMatrix_vacuum]
    rw [div_div_div_cancel_right₀ (sphericalGlobalDimension_ne_zero p hs)]
    exact a
  · intro i
    refine ⟨_,Eq.trans ?_ (center_verlinde p hs R (centerBraidingTwist_induced p) i i i).symm⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ / centerNormalizedS p R vac j = _
    rw [Restriction.vacuum_entry]
    dsimp only
    rw [ribbonTrace_id_eq_ribbonSimpleDimension]
    rfl
  · intro σ
    obtain ⟨π,ε,sign,c,m⟩ := centerHopf_galois_permutation p hs R
      (centerBraidingTwist_induced p) σ
    exact ⟨π,ε,sign,c,fun i => centerSquaredTwistSymmetry p hs R
      (centerBraidingTwist_induced p) σ _ _ (m i)⟩
  · intro j
    have e1 := normalized p hs (e j) 1 (if j = 0 then 1 else 0) (by
      simp only [pow_one]
      rw [Restriction.first_moment p hs R (centerBraidingTwist_induced p),← unit,
        e.injective.eq_iff]
      split <;> simp)
    simp only [pow_one] at e1
    exact e1

end CatLib.MoritaClassification.Palcoux
