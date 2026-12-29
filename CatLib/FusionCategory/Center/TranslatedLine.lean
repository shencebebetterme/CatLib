/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:05:24 +08:00
-/
module

public import CatLib.FusionCategory.Center.NegativeInvolutionRows
public import CatLib.FusionCategory.Center.SphericalCharacter
public import CatLib.FusionCategory.Center.LineCodegree
public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.Modular.TranslatedRows

/-! # Character lines and their translates by a negative central involution

All calculations use the same chosen transfer line for each one-dimensional
character. Only these lines and their translates are paired, not the rest of
the central simples. See S. Palcoux, hexagon 2611.00986v3, Lemma 6.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.NegativeCentralInvolution
open CategoryTheory MonoidalCategory InducedUnit CharacterProjector SphericalCharacter
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 680000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {p : PivotalStructure C} (hs : p.IsSpherical) (Z : NegativeCentralInvolution p)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "L" => SimpleClass (Center C)
local notation "A" => centralClass p hs
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "S" => centerNormalizedS p (r)
local notation "t" => twistScalar ℂ (r)
local notation "J" => tensorSimplePerm Z.obj Z.square
local notation "q" => GrothendieckRing.of Z.obj.1
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2

theorem line_entry (χ : R) (y : L) :
    S (A χ) y = χ (GrothendieckRing.of y.rep.1) / dualCodegree χ := by
  obtain ⟨d,h⟩ := (line p hs χ).dimension_and_transfer hs
  change (r).sMatrix ℂ _ _ / (D) = _
  rw [sMatrix_eq_transfer_character p _ (centerBraidingTwist_induced p) h,d]
  have nz : (D) ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv, mul_assoc, mul_assoc,
    mul_comm (dualCodegree χ)⁻¹,← mul_assoc _ (D)⁻¹,mul_inv_cancel₀ nz,one_mul]

theorem line_symm (i j : L) : S i j = S j i :=
  congrArg (· / (D)) (sMatrix_swap (r) _ _)

theorem pivotal_entry (χ : R) : S (A (pivotalCharacter p)) (A χ) = (dualCodegree χ)⁻¹ := by
  rw [line_entry hs,pivotalCharacter_of,((line p hs χ).dimension_and_transfer hs).1,
    show dualCodegree (pivotalCharacter p) = (D) from
      dualCodegree_conjugate_pivotal p hs (RingEquiv.refl ℂ)]
  have nz : (D) ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  simp [div_eq_mul_inv,nz,mul_comm]

variable [Fintype (SimpleClass (Center C))]

def lineSupport : R ↪ ↥(inducedUnitSupport (C := C)) where
  toFun χ := ⟨A χ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [Restriction.vacuum_induction,(line p hs χ).one]
    exact one_ne_zero⟩⟩
  inj' := by
    intro χ ψ eq
    have e : A χ = A ψ := congrArg Subtype.val eq
    exact (line p hs χ).unique (e.symm ▸ line p hs ψ)

theorem signPairInjective : Function.Injective (Z.signLabel (A)) :=
  signLabel_injective hs Z (lineSupport hs) id (fun i => ((line p hs i).dimension_and_transfer hs).1)

theorem line_twists (χ : R) : t (A χ) = 1 ∧ t (J (A χ)) = χ q :=
  Z.transfer_twists hs (X := lineSupport hs χ) ((line p hs χ).dimension_and_transfer hs).2

theorem line_apart (χ ψ : R) : A χ ≠ J (A ψ) := by
  intro e
  have h := signPairInjective hs Z (a₁ := (false,χ)) (a₂ := (true,ψ)) e
  exact Bool.false_ne_true (congrArg Prod.fst h)

omit [Fintype (SimpleClass (Center C))] in
theorem line_column (χ ψ : R) : S (A χ) (J (A ψ)) = χ q * S (A χ) (A ψ) := by
  change (r).sMatrix ℂ _ _ / (D) = _ * ((r).sMatrix ℂ _ _ / (D))
  rw [sMatrix_sign_column hs Z ((line p hs χ).dimension_and_transfer hs).2, mul_div_assoc]

theorem line_both (χ ψ : R) :
    S (J (A χ)) (J (A ψ)) = χ q * ψ q * S (A χ) (A ψ) := by
  have h := twist_mul_sMatrix_orderTwo (r) Z.obj Z.square (A χ) (A ψ)
  change t (J (A χ)) * t (J (A ψ)) * _ = _ at h
  rw [(line_twists hs Z χ).2,(line_twists hs Z ψ).2,(line_twists hs Z χ).1,
    (line_twists hs Z ψ).1,one_mul,one_mul] at h
  change (r).sMatrix ℂ _ _ / (D) = _ * ((r).sMatrix ℂ _ _ / (D))
  rw [← h,← mul_div_assoc,← mul_assoc,← sq,mul_pow,signValue_sq Z χ,signValue_sq Z ψ,
    one_mul,one_mul]

variable {I : Type*}

def linePairs (ψ : I ↪ R) : Bool × I ↪ L where
  toFun i := Z.signLabel (A) (i.1,ψ i.2)
  inj' := by
    intro i j eq
    have h := signPairInjective hs Z eq
    exact Prod.ext (Prod.mk.inj h).1 (ψ.injective (Prod.mk.inj h).2)

open Modular.TranslatedRows

variable [Fintype I]

omit [Fintype (SimpleClass (Center C))] in
theorem scaled_real (χ : R) {f : ℝ} (hf : dualCodegree χ = 2 * f)
    (ψ : R) {x : ℝ} (entry : χ (GrothendieckRing.of (A ψ).rep.1) = x) :
    S (A χ) (A ψ) = (x : ℂ) / (2 * f) := by rw [line_entry hs,entry,hf]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem sign_norm (χ : R) : ‖χ q‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (Z.signValue_sq χ) (by decide)

/-- The squared mass on any list of negative character lines is at most
the square of the downstairs codegree. -/
theorem signed_line_bound (χ : R) {f : ℝ} (pos : 0 < f) (hf : dualCodegree χ = 2 * f)
    (ψ : I ↪ R) (neg : ∀ i, ψ i q = -1)
    (x : I → ℝ) (entry : ∀ i, χ (GrothendieckRing.of (A (ψ i)).rep.1) = x i) :
    (∑ i, x i ^ 2) ≤ f ^ 2 := by
  let v (y : L) := S (A χ) y - S (J (A χ)) y
  let e := linePairs hs Z ψ
  have left (i : I) : v (e (false,i)) = ((x i / f : ℝ) : ℂ) := by
    change S (A χ) (A (ψ i)) - S (J (A χ)) (A (ψ i)) = _
    rw [line_symm hs (J (A χ)),line_column hs Z,neg,line_symm hs (A (ψ i)),
      scaled_real hs χ hf _ (entry i),Complex.ofReal_div]
    ring
  have right (i : I) : v (e (true,i)) = χ q * ((x i / f : ℝ) : ℂ) := by
    change S (A χ) (J (A (ψ i))) - S (J (A χ)) (J (A (ψ i))) = _
    rw [line_column hs Z,line_both hs Z,neg,scaled_real hs χ hf _ (entry i),Complex.ofReal_div]
    ring
  have total := (pair_mass (S) (line_symm hs)
    (centerNormalizedS_unitary p hs (r) (centerBraidingTwist_induced p)) (line_apart hs Z χ χ)).2
  have h := (restriction v e).1
  rw [pair_weight v e (fun i => x i / f) (sign_norm Z χ) left right] at h
  change (∑ y, ‖v y‖ ^ 2) = 2 at total
  simp only [total, div_pow, ← Finset.sum_div] at h
  exact (div_le_one (sq_pos_of_pos pos)).mp (by linarith)

end CatLib.FusionCenter.NegativeCentralInvolution
