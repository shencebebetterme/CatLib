/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:19:58 +08:00
-/
module

public import CatLib.Models.Ising.Modular
public import CatLib.Models.Ising.UnitaryCoefficients
public import CatLib.FusionCategory.Witt.GaloisCharge
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The Ising models of charges `ζ⁵` and `ζ⁷`

The two ribbon structures on the usual braided Ising category differ by
negation on the spin line. After changing scalars, either can be positive.
We compute the signs, dimensions and charges for the conjugates appearing
in Lin–Wang–Zheng, Theorem 2.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory MonoidalCategory FusionCenter Witt
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The Ising twist `exp(πi/8)` is a primitive sixteenth root of unity. -/
theorem ζ_primitive : IsPrimitiveRoot ζ 16 := by
  unfold ζ
  convert Complex.isPrimitiveRoot_exp 16 (by decide) using 2
  push_cast
  ring

/-- The standard Ising modular category as a Witt group representative. -/
def model : Witt.Model ℂ :=
  Witt.ofCategory ℂ Category (ribbon.isModular_iff_isMugerNondegenerate.mp modular)

/-- The two signs of the spin line, extended by one on the even part. -/
def spinSign (b : Bool) (a : Label) : ℂˣ := if b && a == 2 then -1 else 1

theorem spinSign_mul (b : Bool) (a c d : Label) (h : fusion a c d) :
    spinSign b d = spinSign b a * spinSign b c := by
  cases b <;> fin_cases a <;> fin_cases c <;> fin_cases d <;>
    simp [fusion, spinSign] at h ⊢

/-- Multiplying the spin twist by the grading character. -/
def signedTwist (b : Bool) (a : Label) := spinSign b a * twist a

theorem signedBalancing (b : Bool) (a c d : Label) (h : fusion a c d) :
    (signedTwist b d : ℂ) = (signedTwist b a : ℂ) * (signedTwist b c : ℂ) *
      braiding a c d * braiding c a d := by
  simp only [signedTwist, spinSign_mul b a c d h, Units.val_mul, balancing a c d h]
  ring

theorem signedDual (b : Bool) (a c : Label) (h : channels.allows a c channels.unit) :
    signedTwist b a = signedTwist b c := by
  rw [of_decide_eq_true ((selfDual a c).symm.trans h)]

/-- The original ribbon for `false`, or its sign change for `true`. -/
def signedRibbon (b : Bool) : RibbonStructure Category :=
  recoupling.ribbon braiding (signedTwist b) crossing channels_symmetric
    (signedBalancing b) (signedDual b)

local notation "L" => (GradedVec.simpleClassEquiv ℂ : Label ≃ SimpleClass Category)

theorem signedTrace_line (b : Bool) (a : Label) :
    ((signedRibbon b).trace (𝟙 (show Category from GradedVec.line ℂ a))).asHom =
      ((spinSign b a : ℂ) * dimension a) • 𝟙 (𝟙_ Category) := by
  let u := associator a a a a 0 0
  have dim : dimension a * u = 1 := dimension_mul_F a
  have ne : u ≠ 0 := right_ne_zero_of_mul_eq_one dim
  refine (recoupling.ribbon_trace_line braiding (signedTwist b) crossing channels_symmetric
    (signedBalancing b) (signedDual b) a ((selfDual a a).trans (by simp)) ne).trans ?_
  change (u⁻¹ * (signedTwist b a : ℂ) * braiding a a 0) • 𝟙 (𝟙_ Category) = _
  rw [← eq_inv_of_mul_eq_one_left dim, signedTwist, Units.val_mul]
  congr 1
  linear_combination (dimension a * (spinSign b a : ℂ)) * twist_vacuum_exchange a

theorem signedDimension (b : Bool) (a : Label) :
    ribbonSimpleDimension (signedRibbon b) ((L) a) = (spinSign b a : ℂ) * dimension a := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
  let e := SimpleClass.repOfIso (GradedVec.line ℂ a)
  have eq := (signedRibbon b).trace_conjugate e (𝟙 _)
  rw [Category.id_comp, Iso.inv_hom_id] at eq
  apply (TensorCategory.unitEndEquiv (C := Category) (k := ℂ)).symm_apply_eq.mpr
  apply End.ext
  exact (congrArg End.asHom eq.symm).trans (signedTrace_line b a)

theorem signedTwist_scalar (b : Bool) (a : Label) :
    twistScalar ℂ (signedRibbon b) ((L) a) = (signedTwist b a : ℂ) := by
  let X : Category := GradedVec.line ℂ a
  let e : ((L) a).rep ≅ X := SimpleClass.repOfIso (GradedVec.line ℂ a)
  have he : (signedRibbon b).θ.hom.app X = (signedTwist b a : ℂ) • 𝟙 X := by
    apply FusionChannels.from_line_ext
    rfl
  have nat := (signedRibbon b).θ.hom.naturality e.hom
  change e.hom ≫ (signedRibbon b).θ.hom.app X =
    (signedRibbon b).θ.hom.app ((L) a).rep ≫ e.hom at nat
  erw [he, ← twistScalar_smul_id ℂ (signedRibbon b) ((L) a), Linear.comp_smul,
    Linear.smul_comp, Category.comp_id] at nat
  exact smul_left_injective ℂ (fun h => id_nonzero ((L) a).rep
    (by simpa [h] using e.hom_inv_id.symm)) nat.symm

private theorem spin_sq : dimension 2 ^ 2 = 2 := by
  rw [dimension_spin, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The intrinsic dimension is `1 + 1 + 2 = 4`. -/
theorem model_dim :
    categoricalDimOfIso ℂ (fun i : SimpleClass model.C => drinfeldIso i.rep) = (2 : ℂ) ^ 2 := by
  let p := (signedRibbon false).toBraidingTwist.toPivotal
  let := SimpleClass.fintype ℂ Category
  have eq (i : SimpleClass Category) : squaredNormOfIso ℂ (p.iso.app i.rep) =
      ribbonSimpleDimension (signedRibbon false) i ^ 2 := by
    have h : pivotalDimension ℂ p (i.repᘁ : Category) = pivotalDimension ℂ p i.rep :=
      congrArg (TensorCategory.unitEndEquiv Category ℂ).symm
        ((signedRibbon false).isSpherical i.rep).symm
    rw [squaredNorm_pivotal, h, pow_two]
  rw [categoricalDimOfIso_independent ℂ _ (fun i : SimpleClass Category => p.iso.app i.rep)]
  calc
    _ = ∑ i : SimpleClass Category, ribbonSimpleDimension (signedRibbon false) i ^ 2 :=
      Finset.sum_congr (by ext; simp) fun i _ => eq i
    _ = _ := by
      rw [← (L).sum_comp]
      simp only [signedDimension, Fin.sum_univ_succ]
      norm_num [spinSign, show dimension 0 = 1 from rfl, show dimension 1 = 1 from rfl, spin_sq]

/-- For either sign the multiplicative central charge equals the spin twist. -/
theorem signedCharge (b : Bool) [Fintype (SimpleClass Category)] :
    multiplicativeCentralCharge (signedRibbon b) = (signedTwist b 2 : ℂ) := by
  have h : ribbonGaussSum (signedRibbon b) = (signedTwist b 2 : ℂ) * 2 := by
    unfold ribbonGaussSum
    rw [← (L).sum_comp]
    simp only [signedTwist_scalar, signedDimension, Fin.sum_univ_succ]
    cases b <;> norm_num [signedTwist, spinSign, show dimension 0 = 1 from rfl,
      show dimension 1 = 1 from rfl, spin_sq]
  have norm : ‖(signedTwist b 2 : ℂ)‖ = 1 := by
    rw [← signedTwist_scalar]
    exact ribbonTwist_norm_one _ _
  rw [multiplicativeCentralCharge, h, norm_mul, norm, one_mul, Complex.norm_ofNat,
    Complex.ofReal_ofNat, mul_div_cancel_right₀ _ (by norm_num)]

/-- A ribbon with known charge, global dimension four and one possible
nontrivial simple dimension. The charge uses the intrinsic normalization,
so we do not need to choose an enumeration of simples. -/
structure SpinData (X : Witt.Model ℂ) (d z : ℂ) where
  r : RibbonStructure X.C
  dimensions : ∀ i : SimpleClass X.C,
    ribbonSimpleDimension r i = 1 ∨ ribbonSimpleDimension r i = d
  total : categoricalDimOfIso ℂ (fun i : SimpleClass X.C => drinfeldIso i.rep) = (2 : ℂ) ^ 2
  charge : pivotalCentralCharge r.toBraidingTwist.toPivotal = z

namespace SpinData
variable {X : Witt.Model ℂ} {d z : ℂ} (w : SpinData X d z)

/-- A field automorphism acts on the dimensions and charge of the
underlying ribbon, even if that ribbon has negative spin dimension. -/
def conjugate (σ : ℂ ≃+* ℂ) : SpinData (X.conjugate σ) (σ d) (σ z) where
  r := w.r
  dimensions i := by
    have h : ribbonSimpleDimension (C := (X.conjugate σ).C) w.r i =
        σ (ribbonSimpleDimension w.r i) :=
      conjugate_unit_scalar (C := X.C) σ (w.r.toBraidingTwist.toPivotal.dim i.rep)
    rw [h]
    rcases w.dimensions i with e | e
    · exact Or.inl (by rw [e, map_one])
    · exact Or.inr (congrArg σ e)
  total := by
    refine (conjugate_categoricalDim (C := X.C) σ
      (fun i : SimpleClass X.C => drinfeldIso i.rep)).trans ?_
    rw [w.total, map_pow, map_ofNat]
  charge := by
    have h := dimRoot_conjugate_of_nat_sq σ X
      (fun i : SimpleClass X.C => drinfeldIso i.rep) 2 (by simpa using w.total)
    exact (pivotalCentralCharge_conjugate σ X _ h).trans (congrArg σ w.charge)

/-- Positivity of the spin line suffices for positivity of the ribbon. -/
theorem positive (h : d = dimension 2) : PositiveRibbon w.r := by
  apply (positiveRibbon_iff w.r).mpr
  intro i
  rcases w.dimensions i with e | e
  · exact ⟨1, zero_lt_one, by simpa using e⟩
  · rw [e, h]
    exact dimension_positive 2

theorem multiplicative_charge [Fintype (SimpleClass X.C)] :
    multiplicativeCentralCharge w.r = z :=
  (pivotalCentralCharge_ribbon w.r
    (w.r.isModular_iff_isMugerNondegenerate.mpr X.nd)).symm.trans w.charge

theorem globalFPDim (w : SpinData X (dimension 2) z) : fusionGlobalFPDim (C := X.C) ℂ = 4 := by
  obtain ⟨s, hs⟩ := pseudoUnitary_iff_positiveRibbon.mpr ⟨w.r, w.positive rfl⟩
  have h := w.total
  rw [categoricalDimOfIso_independent ℂ _ s, hs] at h
  apply Complex.ofReal_injective
  rw [h]
  norm_num

end SpinData

/-- Both signs of the Ising ribbon, with their computed simple dimensions and charges. -/
def spinData (b : Bool) :
    SpinData model ((spinSign b 2 : ℂ) * dimension 2) (signedTwist b 2 : ℂ) where
  r := signedRibbon b
  dimensions i := by
    obtain ⟨a, rfl⟩ := (L).surjective i
    change ribbonSimpleDimension (signedRibbon b) ((L) a) = 1 ∨
      ribbonSimpleDimension (signedRibbon b) ((L) a) = _
    rw [signedDimension]
    fin_cases a
    · left; simp [spinSign, dimension]
    · left; simp [spinSign, dimension]
    · right; rfl
  total := model_dim
  charge := by
    let := SimpleClass.fintype ℂ Category
    exact (pivotalCentralCharge_ribbon (signedRibbon b)
      ((signedRibbon b).isModular_iff_isMugerNondegenerate.mpr model.nd)).trans (signedCharge b)

section Conjugation
variable (σ : ℂ ≃+* ℂ)

/-- When `σ(ζ) = ζ³`, this composition sends `ζ` to `ζ¹³`. -/
def twistField := σ.trans (starRingAut : ℂ ≃+* ℂ)

/-- The Ising model with positive spin twist `ζ⁵`. -/
def model21 := model.conjugate (twistField σ)

/-- The positive Ising model of twist `ζ⁷` as a conjugate of the preceding one. -/
def model7 := (model21 σ).conjugate σ

variable (hσ : σ ζ = ζ ^ 3)
include hσ

theorem twistField_ζ : twistField σ ζ = ζ ^ 13 := by
  change star (σ ζ) = _
  rw [hσ, star_pow, star_ζ, inv_pow]
  exact inv_eq_of_mul_eq_one_left (by rw [← pow_add]; exact ζ_pow_sixteen)

omit hσ in
theorem spin_root : dimension 2 = ζ ^ 2 - ζ ^ 6 := by
  change 2 * hadamard = _
  unfold hadamard
  ring

theorem twistField_spin : twistField σ (dimension 2) = -dimension 2 := by
  rw [spin_root, map_sub, map_pow, map_pow, twistField_ζ σ hσ, ← pow_mul, ← pow_mul,
    ← phase_mod, ← phase_mod (13 * 6)]
  change ζ ^ 10 - ζ ^ 14 = _
  rw [show (10 : ℕ) = 8 + 2 from rfl, show (14 : ℕ) = 8 + 6 from rfl, pow_add, pow_add,
    ζ_pow_eight]
  ring

/-- Changing the spin sign gives the positive ribbon on the conjugate of
twist `ζ¹³`. It has central charge `−ζ¹³ = ζ⁵`. -/
def model21Data (hs : σ ζ = ζ ^ 3) : SpinData (model21 σ) (dimension 2) (ζ ^ 5) := by
  have d : twistField σ ((spinSign true 2 : ℂ) * dimension 2) = dimension 2 := by
    simp [spinSign, twistField_spin σ hs]
  have z : twistField σ (signedTwist true 2 : ℂ) = ζ ^ 5 := by
    simp only [signedTwist, Units.val_mul, twist_spin, map_mul, twistField_ζ σ hs]
    rw [show (13 : ℕ) = 8 + 5 from rfl, pow_add, ζ_pow_eight]
    simp [spinSign]
  exact d ▸ z ▸ (spinData true).conjugate (twistField σ)

theorem model7_ζ : (twistField σ).trans σ ζ = ζ ^ 7 := by
  change σ (twistField σ ζ) = _
  rw [twistField_ζ σ hσ, map_pow, hσ, ← pow_mul, ← phase_mod]

/-- Conjugation by `σ` changes the choice of positive ribbon. The conjugate
of the original unsigned Ising ribbon now has positive spin dimension. -/
def model7Data (hs : σ ζ = ζ ^ 3) : SpinData (model7 σ) (dimension 2) (ζ ^ 7) := by
  have d : σ (twistField σ ((spinSign false 2 : ℂ) * dimension 2)) = dimension 2 := by
    change (twistField σ).trans σ ((spinSign false 2 : ℂ) * dimension 2) = _
    rw [show (spinSign false 2 : ℂ) = 1 from rfl, one_mul, spin_root, map_sub, map_pow,
      map_pow, model7_ζ σ hs, ← pow_mul, ← pow_mul, ← phase_mod (7 * 6)]
    change ζ ^ 14 - ζ ^ 10 = _
    rw [show (10 : ℕ) = 8 + 2 from rfl, show (14 : ℕ) = 8 + 6 from rfl, pow_add, pow_add,
      ζ_pow_eight]
    ring
  have z : σ (twistField σ (signedTwist false 2 : ℂ)) = ζ ^ 7 := by
    simp [signedTwist, spinSign]
    exact model7_ζ σ hs
  exact d ▸ z ▸ ((spinData false).conjugate (twistField σ)).conjugate σ

end Conjugation
end CatLib.Ising
