/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:29:39 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootTowerGenerator

/-! # The tower of cyclic extensions

The grading of the index-`M` cover over the index-`N` cover takes the
distinguished generator to `1` in `ℤ/(M/N)`. Consequently the consecutive
powers of two give parity gradings. For nonpivotal input the tower is
strict, and the height of each stage is its index in this sequence.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open QuarterCover (phase phase_lift)
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N M : ℕ} [NeZero N] [NeZero M]
open scoped Classical
variable {k : ℕ} [NeZero k] (hk : M = N * k)

include hk in
omit [NeZero N] [NeZero k] in
theorem slopeRoot_primitive :
    IsPrimitiveRoot ((xi M).val.val ^ (2*N))⁻¹ k := by
  apply IsPrimitiveRoot.inv
  exact IsPrimitiveRoot.pow (NeZero.pos (2*M)) xi_primitive (by rw [hk, mul_assoc])

/-- The `N`-th power of the slope of the root at stage `M`. -/
def slopeRoot : rootsOfUnity k ℂ :=
  rootsOfUnity.mkOfPowEq _ (slopeRoot_primitive hk).pow_eq_one

omit [NeZero N] in
theorem slopeRoot_generates (w : rootsOfUnity k ℂ) :
    w ∈ Subgroup.zpowers (slopeRoot hk) := by
  obtain ⟨n,_,e⟩ := (slopeRoot_primitive hk).eq_pow_of_pow_eq_one
    ((mem_rootsOfUnity' ..).mp w.property)
  refine ⟨n, ?_⟩
  change slopeRoot hk ^ (n : ℤ) = w
  rw [zpow_natCast]
  apply Subtype.ext
  apply Units.ext
  change ((slopeRoot hk).val ^ n).val = w.val.val
  rw [Units.val_pow_eq_pow_val]
  exact e

/-- The cyclic coordinate in which the root object has degree one. -/
def rootCoordinate : rootsOfUnity k ℂ ≃* Multiplicative (ZMod k) :=
  (zmodMulEquivOfGenerator (slopeRoot_generates hk) (Complex.card_rootsOfUnity k)).symm

omit [NeZero N] in
theorem rootCoordinate_pow (n : ℕ) :
    rootCoordinate hk (slopeRoot hk ^ n) = Multiplicative.ofAdd (n : ZMod k) := by
  have e : rootCoordinate hk (slopeRoot hk) = Multiplicative.ofAdd (1 : ZMod k) :=
    zmodMulEquivOfGenerator_symm_apply_generator _ _
  rw [map_pow, e, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- The cyclic extension, with degrees given by powers of the root object. -/
def cyclicGrading : FusionGrading ℂ (Cover C M) (Multiplicative (ZMod k)) where
  degree i := rootCoordinate hk ((grading C hk).degree i)
  mul_degree i j l hn := by rw [(grading C hk).mul_degree i j l hn, map_mul]

theorem cyclicGrading_faithful : (cyclicGrading C hk).IsFaithful :=
  (rootCoordinate hk).surjective.comp (grading_faithful C hk)

theorem cyclicGrading_neutral :
    FusionGrading.component ℂ _ (cyclicGrading C hk) 1 =
      (inclusion C (show N ∣ M from ⟨k,hk⟩)).essImage := by
  rw [← grading_neutral C hk]
  funext A
  apply propext
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  exact map_eq_one_iff _ (rootCoordinate hk).injective

variable {C}

/-- The grading formula on a translated lower-stage simple. -/
theorem grading_translate (i : SimpleClass (Cover C M)) (n : ℕ) (B : Cover C N) [Simple B]
    (e : i.rep ≅ tensorPowerObject (root C M) n ⊗
      (inclusion C (show N ∣ M from ⟨k,hk⟩)).obj B) :
    (grading C hk).degree i = slopeRoot hk ^ n := by
  let F := inclusion C (show N ∣ M from ⟨k,hk⟩)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let : Simple (F.obj B) := FusionImage.simple ℂ F (Functor.FullyFaithful.ofFullyFaithful _) _
  let x := uniform (xi M ^ n) (𝟙_ C)
  let a := SimpleClass.of x
  let b := SimpleClass.of (F.obj B)
  have d : i.rep ≅ a.rep ⊗ b.rep :=
    e ≪≫ ((rootPowerIso C M n ≪≫ (SimpleClass.repOfIso x).symm) ⊗ᵢ
      (SimpleClass.repOfIso (F.obj B)).symm)
  have hb : (grading C hk).degree b = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact (essImage_rep_iff (show N ∣ M from ⟨k,hk⟩) b).mp
      ⟨B,⟨(SimpleClass.repOfIso (F.obj B)).symm⟩⟩
  have hn := (fusion_coeff_ne_zero_iff ℂ a b i).mpr
    ⟨d.hom,fun h => id_nonzero i.rep (by rw [← d.hom_inv_id,h,Limits.zero_comp])⟩
  rw [(grading C hk).mul_degree a b i hn, hb, mul_one]
  apply Subtype.ext
  apply Units.ext
  change pivotalSlope ℂ (pivotal C M) (SimpleClass.of (uniform (xi M ^ n) (𝟙_ C))) ^ N =
    ((slopeRoot hk).val ^ n).val
  rw [slope_uniform, Units.val_pow_eq_pow_val]
  change ((((xi M).val ^ n).val ^ 2)⁻¹) ^ N = (((xi M).val.val ^ (2*N))⁻¹) ^ n
  rw [Units.val_pow_eq_pow_val, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n]

/-- The cyclic coordinate of a translated lower-stage simple is the exponent. -/
theorem cyclicGrading_translate (i : SimpleClass (Cover C M)) (n : ℕ) (B : Cover C N) [Simple B]
    (e : i.rep ≅ tensorPowerObject (root C M) n ⊗
      (inclusion C (show N ∣ M from ⟨k,hk⟩)).obj B) :
    (cyclicGrading C hk).degree i = Multiplicative.ofAdd (n : ZMod k) := by
  change rootCoordinate hk ((grading C hk).degree i) = _
  rw [grading_translate hk i n B e, rootCoordinate_pow]

/-- Translating a spherical simple by `n` powers of the root multiplies
its canonical slope by the inverse `2n`-th power of the phase. -/
theorem slope_translate (i : SimpleClass (Cover C M)) (n : ℕ) (B : BalancedCover.Cover C)
    [Simple B] (e : i.rep ≅ tensorPowerObject (root C M) n ⊗ normalized M B) :
    pivotalSlope ℂ (pivotal C M) i = ((xi M).val.val ^ 2)⁻¹ ^ n := by
  let : Simple (normalized 1 B) :=
    FusionImage.simple ℂ (normalizedFunctor C 1) (Functor.FullyFaithful.ofFullyFaithful _) _
  have h := grading_translate (one_mul M).symm i n (normalized 1 B) e
  have h' := congrArg (fun z : rootsOfUnity M ℂ => z.val.val) h
  change pivotalSlope ℂ (pivotal C M) i ^ (1 : ℕ) =
    ((slopeRoot (one_mul M).symm).val ^ n).val at h'
  rw [pow_one, Units.val_pow_eq_pow_val] at h'
  exact h'

include hk in
omit [NeZero N] [NeZero k] in
/-- A divisor cutoff on the slope is equivalent to divisibility of the
exponent of the translate by the complementary divisor. -/
theorem slope_translate_pow (i : SimpleClass (Cover C M)) (n : ℕ)
    (B : BalancedCover.Cover C) [Simple B]
    (e : i.rep ≅ tensorPowerObject (root C M) n ⊗ normalized M B) :
    pivotalSlope ℂ (pivotal C M) i ^ N = 1 ↔ k ∣ n := by
  rw [slope_translate i n B e, ← pow_mul, Nat.mul_comm n N, pow_mul, inv_pow, ← pow_mul]
  exact (slopeRoot_primitive hk).pow_eq_one_iff_dvd _

/-- The same exponent formula holds for translates of a normalized simple
at every divisor, including each parity grading of the tower. -/
theorem cyclicGrading_normalized_translate (i : SimpleClass (Cover C M)) (n : ℕ)
    (B : BalancedCover.Cover C) [Simple B]
    (e : i.rep ≅ tensorPowerObject (root C M) n ⊗ normalized M B) :
    (cyclicGrading C hk).degree i = Multiplicative.ofAdd (n : ZMod k) := by
  let : Simple (normalized N B) :=
    FusionImage.simple ℂ (normalizedFunctor C N) (Functor.FullyFaithful.ofFullyFaithful _) _
  exact cyclicGrading_translate hk i n (normalized N B) e

/-- On stage `r`, the `2^s`-th power of the slope kills precisely the
translates whose exponent is divisible by `2^(r-s)`. -/
theorem tower_filtration_translate {s r : ℕ} (le : s ≤ r)
    (i : SimpleClass (Cover C (2 ^ r))) (n : ℕ)
    (B : BalancedCover.Cover C) [Simple B]
    (e : i.rep ≅ tensorPowerObject (root C (2 ^ r)) n ⊗ normalized (2 ^ r) B) :
    pivotalSlope ℂ (pivotal C (2 ^ r)) i ^ (2 ^ s : ℕ) = 1 ↔ 2 ^ (r-s) ∣ n :=
  slope_translate_pow (show (2 : ℕ) ^ r = 2 ^ s * 2 ^ (r-s) by
    rw [← pow_add, Nat.add_sub_of_le le]) i n B e

variable (C)

/-- The neutral part of the full cyclic grading is the sphericalization. -/
theorem normalized_neutral (M : ℕ) [NeZero M] :
    FusionGrading.component ℂ _ (cyclicGrading C (one_mul M).symm) 1 =
      (normalizedFunctor C M).essImage := by
  rw [cyclicGrading_neutral, normalized_image]

/-- The parity grading at the successive stages of the tower. -/
def parity (r : ℕ) : FusionGrading ℂ (Cover C (2 ^ (r+1))) (Multiplicative (ZMod 2)) :=
  cyclicGrading C (pow_succ 2 r)

theorem parity_translate (r : ℕ) (i : SimpleClass (Cover C (2 ^ (r+1)))) (n : ℕ)
    (B : BalancedCover.Cover C) [Simple B]
    (e : i.rep ≅ tensorPowerObject (root C (2 ^ (r+1))) n ⊗ normalized (2 ^ (r+1)) B) :
    (parity C r).degree i = Multiplicative.ofAdd (n : ZMod 2) :=
  cyclicGrading_normalized_translate (pow_succ 2 r) i n B e

/-- The inclusion of one stage into the next. -/
abbrev step (r : ℕ) : Cover C (2 ^ r) ⥤ Cover C (2 ^ (r+1)) :=
  inclusion C (pow_dvd_pow 2 (Nat.le_succ r))

/-- Each step in the tower is strict and is a faithful order-two extension. -/
theorem tower_step (r : ℕ) :
    ¬ (step C r).EssSurj ∧ (parity C r).IsFaithful ∧
      FusionGrading.component ℂ _ (parity C r) 1 = (step C r).essImage :=
  ⟨inclusion_strict C _ (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r)),
    cyclicGrading_faithful C _, cyclicGrading_neutral C _⟩

/-- The slope filtration on a power-of-two stage recovers all earlier images. -/
theorem tower_filtration {s r : ℕ} (le : s ≤ r) :
    (inclusion C (pow_dvd_pow 2 le)).essImage =
      (fun X => ∀ i : SimpleClass (Cover C (2^r)), (∃ f : i.rep ⟶ X, f ≠ 0) →
        pivotalSlope ℂ (pivotal C (2^r)) i ^ (2^s : ℕ) = 1) :=
  funext fun X => propext (essImage_iff_slope _ X)

/-- For a nonpivotal base the strict tower realizes successive heights and ranks. -/
theorem tower (h : ¬ Nonempty (PivotalStructure C)) (r : ℕ) :
    pivotalHeight (Cover C (2 ^ r)) = r ∧
      Nat.card (SimpleClass (Cover C (2 ^ r))) = 2 ^ (r+1) * Nat.card (SimpleClass C) ∧
      ¬ (step C r).EssSurj ∧ (parity C r).IsFaithful ∧
      FusionGrading.component ℂ _ (parity C r) 1 = (step C r).essImage :=
  ⟨height C h r, rank_pow C r, tower_step C r⟩

end CatLib.RootCover
