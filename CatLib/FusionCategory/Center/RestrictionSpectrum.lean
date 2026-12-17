/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 12:46:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness
public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.FusionCategory.Center.InductionProjectionFormula
public import CatLib.FusionCategory.Center.InductionGram
public import CatLib.FusionCategory.Center.DualMultiplicity
public import CatLib.FusionCategory.Indicators.SecondIndicator
public import CatLib.Modular.CategoricalDimensionQuotient

/-! # The spectrum of central restriction

For the forgetful functor `F : Z(C) ⥤ C` write `L b i = [F(b) : i]` and
`m b = L b 𝟙`. Balancing, the projection formula and the first indicator
prove `S m = T m = m`. The Gram matrix `L Lᵀ` then follows by evaluating
the Hopf character at the tensor product `bᘁ ⊗ c`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate

attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
local notation "L" => SimpleClass (Center C)
local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ

/-- The restriction matrix with rows indexed by simple central objects. -/
def coeff (b : L) (i : I) : ℕ := Module.finrank ℂ (i.rep ⟶ b.rep.1)

/-- The column indexed by the tensor unit. -/
def vacuum (b : L) : ℕ := coeff b u

theorem vacuum_eq (b : L) : vacuum b = Module.finrank ℂ (𝟙_ C ⟶ b.rep.1) :=
  (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl _)).finrank_eq

variable [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem vacuum_unit : vacuum (fusionUnitClass (C := Center C) ℂ) = 1 := by
  let e := (Center.forget C).mapIso (fusionUnitClassRepIso ℂ)
  have q : (fusionUnitClass (C := Center C) ℂ).rep.1 ≅ (u).rep := e ≪≫ (fusionUnitClassRepIso ℂ).symm
  exact (Linear.homCongr ℂ (Iso.refl (u).rep) q).finrank_eq.trans (by simp [simpleClass_hom_finrank])

omit [Fintype (SimpleClass (Center C))] [IsFusionCategory ℂ (Center C)] in
theorem induction_coeff (b : L) (i : I) :
    Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ i.rep) = coeff b i :=
  adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2 i b

omit [Fintype (SimpleClass (Center C))] [IsFusionCategory ℂ (Center C)] in
theorem vacuum_induction (b : L) :
    Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) = vacuum b := by
  let e := (inductionAdjunction (C := C) ℂ).1.mapIso (fusionUnitClassRepIso ℂ)
  exact (Linear.homCongr ℂ (Iso.refl b.rep) e.symm).finrank_eq.trans (induction_coeff b _)

/-- The squared norm of the vacuum column is the rank of the base. -/
theorem vacuum_norm : ∑ b : L, vacuum b * vacuum b = Nat.card I := by
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  rw [Nat.card_eq_fintype_card, ← inducedUnit_end_finrank]
  refine Eq.trans ?_ (hom_finrank_image ℂ (𝟭 (Center C)) U U).symm
  apply Finset.sum_congr rfl
  intro b _
  change _ = Module.finrank ℂ (b.rep ⟶ U) * Module.finrank ℂ (U ⟶ b.rep)
  rw [← simple_hom_finrank_swap ℂ b.rep U, vacuum_induction]

/-- Restriction is dominant. Every base simple occurs in some restriction. -/
theorem dominant (i : I) : ∃ b : L, 0 < coeff b i := by
  have h := induction_gram_tensor i i
  change ∑ b : L, coeff b i * coeff b i = _ at h
  by_contra! H
  have z (b : L) : coeff b i = 0 := Nat.eq_zero_of_le_zero (H b)
  simp only [z, mul_zero, Finset.sum_const_zero] at h
  have pos : 0 < Module.finrank ℂ (i.rep ⊗ (u).rep ⟶ (u).rep ⊗ i.rep) := by
    let e := whiskerLeftIso i.rep (fusionUnitClassRepIso ℂ) ≪≫ ρ_ i.rep
    let f := whiskerRightIso (fusionUnitClassRepIso ℂ) i.rep ≪≫ λ_ i.rep
    rw [(Linear.homCongr ℂ e f).finrank_eq, simpleClass_hom_finrank, ite_eq_left rfl]
    decide
  exact (Nat.lt_irrefl 0) (h.symm ▸ (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨u, Finset.mem_univ _, pos⟩))

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem gram (b c : L) :
    ∑ i : I, coeff b i * coeff c i = Module.finrank ℂ (c.rep.1 ⟶ b.rep.1) := by
  refine Eq.trans ?_ (hom_finrank_image ℂ (𝟭 C) c.rep.1 b.rep.1).symm
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (_ * ·) (simple_hom_finrank_swap ℂ i.rep c.rep.1)

/-- Restriction Gram entries are coefficients of tensoring by the induced unit. -/
theorem gram_eq_fusion (b c : L) :
    ∑ i : I, coeff b i * coeff c i =
      ∑ k : L, vacuum k * fusionMultiplicity ℂ b.rep k.rep c.rep := by
  let e := (inductionAdjunction (C := C) ℂ).1.mapIso (ρ_ b.rep.1).symm ≪≫
    centralInduction_projection ℂ b.rep (𝟙_ C)
  erw [gram, ← (adjointHomLinearEquiv ℂ (inductionAdjunction (C := C) ℂ).2 c.rep b.rep.1).finrank_eq]
  refine (Linear.homCongr ℂ (Iso.refl c.rep) e).finrank_eq.trans ?_
  exact (hom_finrank_image ℂ (tensorLeft b.rep) c.rep (centralInductionObj ℂ (𝟙_ C))).trans
    (Finset.sum_congr rfl fun k _ => congrArg (· * _) (vacuum_induction k))

variable (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)
local notation "T" => twistScalar ℂ r
local notation "d" => fun b : L => ribbonTrace ℂ r (SimpleClass.rep b) (𝟙 _)

include ht in
theorem twist_fixed (b : L) : T b * vacuum b = (vacuum b : ℂ) := by
  by_cases h : vacuum b = 0
  · simp [h]
  have supp : b ∈ inducedUnitSupport (C := C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [vacuum_induction]; exact h⟩
  rw [inducedUnitSupport_twist p r ht b supp, one_mul]

private theorem moment (i : I) (n : ℕ) :
    ∑ b : L, (coeff b i : ℂ) * T b ^ n * (d) b = inductionTwistTrace r i n := by
  have h := ribbonTrace_twist_pow ℂ r (centralInductionObj ℂ i.rep) n
  simp only [induction_coeff] at h
  exact h.symm

include hs ht

theorem first_moment (i : I) :
    ∑ b : L, (coeff b i : ℂ) * T b * (d) b = if i = u then D else 0 := by
  have h := moment r i 1
  simp only [pow_one] at h
  rw [h]
  by_cases hi : i = u
  · rw [ite_eq_left hi, hi, inductionTwistTrace_unit p hs r ht]
  rw [ite_eq_right hi]
  have z := induction_twistTrace_zero_of_hom_zero p hs r ht i.rep (by
    intro f
    by_contra hf
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    have : IsIso f := (isIso_iff_nonzero f).mpr hf
    exact hi (by simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩))
  simp only [inductionTwistTrace, pow_one]
  exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm z).trans (map_zero _)

theorem second_moment (i : I) :
    ∑ b : L, (coeff b i : ℂ) * T b ^ 2 * (d) b = D * secondIndicator p i.rep :=
  (moment r i 2).trans (induction_twistSquare_trace p hs r ht i.rep)

/-- The normalized Hopf matrix fixes the column of the induced unit. -/
theorem s_fixed (b : L) :
    ∑ k : L, centerNormalizedS p r b k * vacuum k = (vacuum b : ℂ) := by
  have nz := sphericalGlobalDimension_ne_zero p hs
  have tn : T b ≠ 0 :=
    (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b)).isUnit.ne_zero
  apply mul_left_cancel₀ (mul_ne_zero nz tn)
  calc
    _ = ∑ k : L, (vacuum k : ℂ) * (T b * T k * r.sMatrix ℂ b k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change D * T b * (r.sMatrix ℂ b k / D * _) = _
      rw [show (vacuum k : ℂ) * (T b * T k * r.sMatrix ℂ b k) =
        T b * (T k * vacuum k) * r.sMatrix ℂ b k by ring, twist_fixed p r ht]
      field_simp
    _ = ∑ j : L, ((∑ i : I, coeff b i * coeff j i : ℕ) : ℂ) * T j * (d) j := by
      simp_rw [sMatrix_balancing_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gram_eq_fusion]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]
    _ = ∑ i : I, (coeff b i : ℂ) * (∑ j : L, (coeff j i : ℂ) * T j * (d) j) := by
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [first_moment p hs r ht]
      rw [mul_assoc, twist_fixed p r ht]
      simp [vacuum, mul_comm]

local notation "S" => centerNormalizedS p r

omit hs ht [Fintype (SimpleClass (Center C))] in
theorem vacuum_entry (k : L) :
    S (fusionUnitClass ℂ) k = (d) k / D := by
  change r.sMatrix ℂ _ _ / D = _
  rw [ModularDimension.sMatrix_vacuum]

omit ht in
private theorem column (b c l : L) :
    (∑ k : L, S k l * (fusionMultiplicity ℂ b.rep k.rep c.rep : ℂ)) =
      conj (S b l) * S c l / S (fusionUnitClass ℂ) l := by
  let t := fusionDualClass ℂ b
  have swap (k : L) : fusionMultiplicity ℂ b.rep k.rep c.rep =
      fusionMultiplicity ℂ t.rep c.rep k.rep := by
    apply Nat.cast_injective (R := ℤ)
    exact (congrArg (fun M : Matrix L L ℤ => M k c) (simpleFusionMatrix_dual ℂ b)).symm
  have eq : (∑ k : L, r.sMatrix ℂ k l * (fusionMultiplicity ℂ b.rep k.rep c.rep : ℂ)) =
      hopfTrace r l.rep (t.rep ⊗ c.rep) := by
    rw [hopfTrace_sum_simples]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm, swap, sMatrix_swap r k l]
    rfl
  have dr : conj D = D := by simp only [map_sum, map_pow, sphericalDimension_real p hs]
  have hd := ribbonDimension_ne_zero r l
  have nz := sphericalGlobalDimension_ne_zero p hs
  rw [vacuum_entry]
  change (∑ k : L, r.sMatrix ℂ k l / D * _) =
    conj (r.sMatrix ℂ b l / D) * (r.sMatrix ℂ c l / D) / _
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq, map_div₀, dr, ← sMatrix_dual_left, sMatrix_swap r _ l, sMatrix_swap r c l]
  have ht := hopfTrace_tensor r l.rep t.rep c.rep
  change _ = r.sMatrix ℂ l t * r.sMatrix ℂ l c at ht
  field_simp
  exact ht

/-- Diagonalize the row Gram matrix by the normalized S matrix. -/
theorem spectrum (b c : L) :
    ∑ i : I, (coeff b i : ℂ) * coeff c i =
      ∑ l : L, conj (S b l) * S c l / S (fusionUnitClass ℂ) l * vacuum l := by
  simp only [← Nat.cast_mul, ← Nat.cast_sum]
  rw [gram_eq_fusion, Nat.cast_sum]
  simp only [Nat.cast_mul]
  calc
    _ = ∑ k : L, (∑ l : L, S k l * vacuum l) * (fusionMultiplicity ℂ b.rep k.rep c.rep : ℂ) := by
      simp_rw [s_fixed p hs r ht]
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← column p hs r b c l, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- A linear relation on the S columns indexed by constituents of the induced
unit holds on all columns of the restriction matrix. -/
theorem column_relation (w : L → ℂ)
    (hw : ∀ l, vacuum l ≠ 0 → ∑ c : L, w c * S c l = 0) (i : I) :
    ∑ c : L, w c * coeff c i = 0 := by
  let x (j : I) := ∑ c : L, w c * coeff c j
  have orth (b : L) : ∑ j : I, (coeff b j : ℂ) * x j = 0 := by
    unfold x
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ c : L, w c * (∑ j : I, (coeff b j : ℂ) * coeff c j) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        simp_rw [spectrum p hs r ht, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro l _
        by_cases h : vacuum l = 0
        · simp [h]
        calc
          _ = (∑ c : L, w c * S c l) * (conj (S b l) / S (fusionUnitClass ℂ) l * vacuum l) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ => by ring
          _ = _ := by rw [hw l h, zero_mul]
  have z : ∑ j : I, (Complex.normSq (x j) : ℂ) = 0 := by
    simp_rw [Complex.normSq_eq_conj_mul_self]
    have ex (j) : conj (x j) = ∑ b : L, conj (w b) * coeff b j := by simp [x]
    simp_rw [ex, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orth, mul_zero, Finset.sum_const_zero]
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at z
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (x j))).mp z i (Finset.mem_univ _))

/-- The second Frobenius–Schur indicator as the restriction of the
twist-squared vacuum row. -/
theorem indicator (i : I) :
    ∑ c : L, (T c ^ 2 * S c (fusionUnitClass ℂ)) * coeff c i = secondIndicator p i.rep := by
  have nz := sphericalGlobalDimension_ne_zero p hs
  apply mul_left_cancel₀ nz
  rw [Finset.mul_sum, ← second_moment p hs r ht]
  apply Finset.sum_congr rfl
  intro c _
  have swap : S c (fusionUnitClass ℂ) = S (fusionUnitClass ℂ) c :=
    congrArg (· / D) (sMatrix_swap r c _)
  rw [swap, vacuum_entry]
  field_simp

/-- If the relevant S columns are real at one row, the restriction of that
row is self-dual, even if the central object is not. -/
theorem selfDual_of_real (b : L)
    (real : ∀ l, vacuum l ≠ 0 → conj (S b l) = S b l) :
    Nonempty (b.rep.1 ≅ b.rep.1ᘁ) := by
  let a := fusionDualClass ℂ b
  let e := (Center.forget C).mapIso
    (@SimpleClass.repOfIso _ _ _ (b.repᘁ : Center C) (simple_rightDual ℂ b.rep))
  suffices Nonempty (b.rep.1 ≅ a.rep.1) from this.map fun q => q ≪≫ e
  let (X : C) : Projective X := FusionCategory.projective ℂ _
  apply projective_iso_of_finrank_hom_simple ℂ
  intro i
  rw [← simple_hom_finrank_swap ℂ i.rep, ← simple_hom_finrank_swap ℂ i.rep]
  let w (c : L) : ℂ := (if b = c then 1 else 0) - (if a = c then 1 else 0)
  have wh (l : L) (hl : vacuum l ≠ 0) : ∑ c : L, w c * S c l = 0 := by
    have dual : S a l = conj (S b l) := by
      have dr : conj D = D := by simp only [map_sum, map_pow, sphericalDimension_real p hs]
      change r.sMatrix ℂ (fusionDualClass ℂ b) l / D = conj (r.sMatrix ℂ b l / D)
      rw [sMatrix_dual_left, map_div₀, dr]
    simp [w, sub_mul, ite_mul, Finset.sum_sub_distrib, dual, real l hl]
  have q := column_relation p hs r ht w wh i
  simp only [w, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_eq_zero, Nat.cast_inj] at q
  exact q

/-- Testing a proposed indicator against the S columns on the induced-unit
support suffices to recover it on every simple. -/
theorem indicator_of_difference (a b : L) (h : ∀ l, vacuum l ≠ 0 →
    ∑ c : L, T c ^ 2 * S c (fusionUnitClass ℂ) * S c l = S a l - S b l) (i : I) :
    secondIndicator p i.rep = (coeff a i : ℂ) - coeff b i := by
  let w (c : L) : ℂ := T c ^ 2 * S c (fusionUnitClass ℂ) -
    ((if a = c then 1 else 0) - (if b = c then 1 else 0))
  have wh (l : L) (hl : vacuum l ≠ 0) : ∑ c : L, w c * S c l = 0 := by
    simp [w, sub_mul, ite_mul, Finset.sum_sub_distrib, h l hl]
  have q := column_relation p hs r ht w wh i
  simpa [w, sub_mul, ite_mul, Finset.sum_sub_distrib, indicator p hs r ht,
    sub_eq_zero] using q

end CatLib.FusionCenter.Restriction
