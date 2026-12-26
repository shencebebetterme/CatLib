/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.Equivalence.Ribbon
public import Canon.Lemmas.TensorCat.ModularRelations
public import Canon.Lemmas.TensorCat.TwistFiniteOrder
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
/-! # Gauss sums and central charges on a system of representatives; the phase of a class -/

universe w v u

section ChargePhase

open Complex Real

namespace TensorCat

/-- The inclusion `ℚ/8ℤ → ℝ/8ℤ` sends the class of a rational number to the class of the same
number. -/
theorem ratCircleToReal_coe (q : ℚ) :
    ratCircleToReal (q : AddCircle (8 : ℚ)) = ((q : ℝ) : AddCircle (8 : ℝ)) := rfl

/-- The phase of the class of a rational number `q` is `exp(2πi q/8)`. -/
theorem chargePhase_coe (q : ℚ) :
    chargePhase (q : AddCircle (8 : ℚ)) = Complex.exp (2 * π * I * q / 8) := by
  rw [chargePhase, ratCircleToReal_coe, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The phase of the class `0` is `1`. -/
theorem chargePhase_zero : chargePhase 0 = 1 := by
  simp [chargePhase]

/-- The phase of a multiple is the power of the phase. -/
theorem chargePhase_nsmul (n : ℕ) (c : AddCircle (8 : ℚ)) :
    chargePhase (n • c) = chargePhase c ^ n := by
  simp [chargePhase, AddCircle.toCircle_nsmul]

/-- The inclusion `ℚ/8ℤ → ℝ/8ℤ` is injective. -/
theorem ratCircleToReal_injective : Function.Injective ratCircleToReal := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [ratCircleToReal_coe, AddCircle.coe_eq_zero_iff] at hc
    obtain ⟨n, hn⟩ := hc
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨n, ?_⟩
    have : ((n • (8 : ℚ) : ℚ) : ℝ) = (q : ℝ) := by
      rw [← hn]; simp
    exact_mod_cast this

/-- Distinct classes of `ℚ/8ℤ` have distinct phases. -/
theorem chargePhase_injective : Function.Injective chargePhase := by
  intro c d h
  apply ratCircleToReal_injective
  apply AddCircle.injective_toCircle (by norm_num : (8 : ℝ) ≠ 0)
  exact Circle.coe_injective h

/-- Only the class `0` has phase `1`. -/
theorem chargePhase_eq_one_iff (c : AddCircle (8 : ℚ)) : chargePhase c = 1 ↔ c = 0 := by
  rw [← chargePhase_zero]; exact chargePhase_injective.eq_iff

/-- The phases of the classes of `ℚ/8ℤ` are exactly the complex roots of unity. -/
theorem mem_range_chargePhase_iff (ξ : ℂ) :
    ξ ∈ Set.range chargePhase ↔ ∃ n : ℕ, n ≠ 0 ∧ ξ ^ n = 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    induction c using QuotientAddGroup.induction_on with
    | H q =>
      refine ⟨8 * q.den, by simp, ?_⟩
      rw [← chargePhase_nsmul, chargePhase_eq_one_iff, ← AddCircle.coe_nsmul,
        AddCircle.coe_eq_zero_iff]
      refine ⟨q.num, ?_⟩
      have h := Rat.mul_den_eq_num q
      simp only [nsmul_eq_mul, zsmul_eq_mul]
      push_cast
      rw [← h]; ring
  · rintro ⟨n, hn, h⟩
    have : NeZero n := ⟨hn⟩
    have hξ : ξ ≠ 0 := by
      rintro rfl
      simp [hn] at h
    obtain ⟨i, -, hi⟩ := (Complex.mem_rootsOfUnity n (Units.mk0 ξ hξ)).1
      (by rw [_root_.mem_rootsOfUnity]; ext; simpa using h)
    refine ⟨((8 * i / n : ℚ) : AddCircle (8 : ℚ)), ?_⟩
    rw [chargePhase_coe, ← Units.val_mk0 hξ, ← hi]
    congr 1
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp

/-- The phase of the class recovered from a root of unity is that root of unity. -/
theorem chargePhase_chargeOfPhase {ξ : ℂ} {n : ℕ} (hn : n ≠ 0) (h : ξ ^ n = 1) :
    chargePhase (chargeOfPhase ξ) = ξ := by
  have h' : ∃ c, chargePhase c = ξ := (mem_range_chargePhase_iff ξ).2 ⟨n, hn, h⟩
  rw [chargeOfPhase, dite_eq_left h']
  exact h'.choose_spec

/-- The class recovered from a complex number that is not a root of unity is `0`. -/
theorem chargeOfPhase_of_not_root {ξ : ℂ} (h : ∀ n : ℕ, n ≠ 0 → ξ ^ n ≠ 1) :
    chargeOfPhase ξ = 0 := by
  rw [chargeOfPhase, dite_eq_right]
  rintro ⟨c, hc⟩
  obtain ⟨n, hn, h1⟩ := (mem_range_chargePhase_iff ξ).1 ⟨c, hc⟩
  exact h n hn h1

/-- The class recovered from `0` is `0`. -/
theorem chargeOfPhase_zero : chargeOfPhase 0 = 0 :=
  chargeOfPhase_of_not_root fun n hn => by simp [hn]

/-- The subgroup `(1/2)ℤ/8ℤ` of `ℚ/8ℤ` consists of the classes killed by `16`. -/
theorem mem_zmultiples_half_iff (c : AddCircle (8 : ℚ)) :
    c ∈ AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) ↔ 16 • c = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    simp only
    rw [smul_comm, ← AddCircle.coe_nsmul]
    have : (16 • (1 / 2 : ℚ) : ℚ) = 8 := by norm_num
    rw [this, AddCircle.coe_period, smul_zero]
  · intro h
    induction c using QuotientAddGroup.induction_on with
    | H q =>
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      simp only
      rw [← AddCircle.coe_zsmul]
      congr 1
      simp only [zsmul_eq_mul, nsmul_eq_mul] at hn ⊢
      push_cast at hn
      linarith

/-- A class lies in `(1/2)ℤ/8ℤ` exactly when its phase is a sixteenth root of unity. -/
theorem mem_zmultiples_half_iff_chargePhase (c : AddCircle (8 : ℚ)) :
    c ∈ AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) ↔
      chargePhase c ^ 16 = 1 := by
  rw [mem_zmultiples_half_iff, ← chargePhase_nsmul, chargePhase_eq_one_iff]

/-- The class recovered from a sixteenth root of unity lies in `(1/2)ℤ/8ℤ`, and conversely for
roots of unity. -/
theorem chargeOfPhase_mem_zmultiples_half_iff {ξ : ℂ} {n : ℕ} (hn : n ≠ 0) (h : ξ ^ n = 1) :
    chargeOfPhase ξ ∈ AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) ↔
      ξ ^ 16 = 1 := by
  rw [mem_zmultiples_half_iff_chargePhase, chargePhase_chargeOfPhase hn h]

end TensorCat

end ChargePhase

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Field

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

variable {k} in
/-- In a pre-modular category the Gauss sum is the sum `∑ θ_X^ε · dim(X)^2` over the classes of
simple objects. -/
theorem IsPremodular.gaussSum_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) (ε : ℤˣ) :
    gaussSum k θ ε = gaussSumAux k θ ε :=
  ite_eq_left h

variable {k} in
/-- The Gauss sum is `0` when the category with its automorphism `θ` is not pre-modular. -/
theorem gaussSum_of_not_isPremodular {θ : 𝟭 C ≅ 𝟭 C} (h : ¬ IsPremodular k θ) (ε : ℤˣ) :
    gaussSum k θ ε = 0 :=
  ite_eq_right h

/-- The sum `∑ θ_X^ε · dim(X)^2` on a finite system of representatives of the simple objects:
a family of simple objects, pairwise non-isomorphic and containing an isomorphic copy of every
simple object. -/
theorem gaussSumAux_eq_sum_of_complete {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) :
    gaussSumAux k θ ε =
      ∑ i, twistScalar k θ (S i) ^ (ε : ℤ) * ribbonScalarDim k θ (S i) ^ 2 :=
  finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete k S hinj hsurj θ
    fun t d => t ^ (ε : ℤ) * d ^ 2

/-- The Gauss sum of a pre-modular category on a finite system of representatives of the simple
objects: a family of simple objects, pairwise non-isomorphic and containing an isomorphic copy
of every simple object. -/
theorem IsPremodular.gaussSum_eq_sum_of_complete {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (ε : ℤˣ) :
    gaussSum k θ ε =
      ∑ i, twistScalar k θ (S i) ^ (ε : ℤ) * ribbonScalarDim k θ (S i) ^ 2 := by
  rw [h.gaussSum_eq, gaussSumAux_eq_sum_of_complete k S hinj hsurj θ ε]

end Field

section Embedding

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Positivity does not depend on the representatives: `θ` is positive for the embedding `φ`
if and only if the category is pre-modular and `φ` maps the dimension of every simple object
to a positive real number. -/
theorem isPositiveTwist_iff_forall_simple (φ : k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) :
    IsPositiveTwist φ θ ↔ IsPremodular k θ ∧
      ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ φ (ribbonScalarDim k θ X) = (r : ℂ) := by
  refine and_congr_right fun _ => ⟨fun h X hX => ?_, fun h a => h a.out inferInstance⟩
  obtain ⟨r, hr, hd⟩ := h (SimpleClass.mk X)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  exact ⟨r, hr, by rw [← ribbonScalarDim_eq_of_iso k θ e, hd]⟩

/-- The multiplicative central charge is `0` when the category with its automorphism `θ` is
not pre-modular. -/
theorem centralCharge_of_not_isPremodular (φ : k →+* ℂ) {θ : 𝟭 C ≅ 𝟭 C}
    (h : ¬ IsPremodular k θ) : centralCharge φ θ = 0 := by
  rw [centralCharge, ite_eq_right h]

/-- The multiplicative central charge is the quotient `φ(τ^+) / √(φ(dim C))` for every
automorphism `θ` of the identity functor: outside the pre-modular categories both sides are
`0`. -/
theorem centralCharge_eq (φ : k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) :
    centralCharge φ θ =
      φ (gaussSum k θ 1) / (Real.sqrt (φ (premodularDim k θ)).re : ℝ) := by
  by_cases h : IsPremodular k θ
  · rw [centralCharge, ite_eq_left h]
  · rw [centralCharge_of_not_isPremodular φ h, gaussSum_of_not_isPremodular h, map_zero,
      zero_div]

end Embedding

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Over `ℂ` with the identity embedding, a twist is positive when the category is pre-modular
and the dimension of the chosen representative of every class of simple objects is a positive
real number. -/
theorem isPositiveTwist_id_iff (θ : 𝟭 C ≅ 𝟭 C) :
    IsPositiveTwist (RingHom.id ℂ) θ ↔ IsPremodular ℂ θ ∧
      ∀ a : SimpleClass C, ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ a.out = (r : ℂ) :=
  Iff.rfl

/-- Over `ℂ` with the identity embedding, the multiplicative central charge is the quotient
`τ^+ / √(dim C)`. -/
theorem centralCharge_id (θ : 𝟭 C ≅ 𝟭 C) :
    centralCharge (RingHom.id ℂ) θ =
      gaussSum ℂ θ 1 / (Real.sqrt (premodularDim ℂ θ).re : ℝ) :=
  centralCharge_eq (RingHom.id ℂ) θ

/-- The additive central charge is `0` when the category with its automorphism `θ` is not
pre-modular. -/
theorem additiveCentralCharge_of_not_isPremodular {θ : 𝟭 C ≅ 𝟭 C} (h : ¬ IsPremodular ℂ θ) :
    additiveCentralCharge θ = 0 := by
  rw [additiveCentralCharge, ite_eq_right h]

/-- The additive central charge is the class of the multiplicative central charge for every
automorphism `θ` of the identity functor: outside the pre-modular categories both sides are
`0`. -/
theorem additiveCentralCharge_eq (θ : 𝟭 C ≅ 𝟭 C) :
    additiveCentralCharge θ = chargeOfPhase (centralCharge (RingHom.id ℂ) θ) := by
  by_cases h : IsPremodular ℂ θ
  · rw [additiveCentralCharge, ite_eq_left h]
  · rw [additiveCentralCharge_of_not_isPremodular h, centralCharge_of_not_isPremodular _ h,
      chargeOfPhase_zero]

/-- The multiplicative central charge of a pre-modular category on a finite system of
representatives of the simple objects: `ξ = (∑ θ_X dim(X)^2) / √(∑ dim(X)^2)`. -/
theorem centralCharge_eq_of_complete {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular ℂ θ) :
    centralCharge (RingHom.id ℂ) θ =
      (∑ i, twistScalar ℂ θ (S i) * ribbonScalarDim ℂ θ (S i) ^ 2) /
        (Real.sqrt (∑ i, ribbonScalarDim ℂ θ (S i) ^ 2).re : ℝ) := by
  rw [centralCharge_id, h.gaussSum_eq_sum_of_complete ℂ S hinj hsurj, h.premodularDim_eq,
    premodularDimAux_eq_sum_of_complete ℂ S hinj hsurj]
  simp

/-- The defining property of the additive central charge `c`: when the multiplicative central
charge `ξ` is a root of unity, `exp(2πi c/8) = ξ`. -/
theorem chargePhase_additiveCentralCharge (θ : 𝟭 C ≅ 𝟭 C) {n : ℕ} (hn : n ≠ 0)
    (h : centralCharge (RingHom.id ℂ) θ ^ n = 1) :
    chargePhase (additiveCentralCharge θ) = centralCharge (RingHom.id ℂ) θ := by
  rw [additiveCentralCharge_eq]
  exact chargePhase_chargeOfPhase hn h

end Complex

section RightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The trace of an endomorphism with respect to `θ` does not depend on the choice of the
duals: two structures of category with right duals give the same trace. -/
theorem ribbonTrace_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (f : X ⟶ X) : @ribbonTrace C _ _ _ r₁ θ X f = @ribbonTrace C _ _ _ r₂ θ X f := by
  let _ := r₂
  exact (@ribbonTrace_eq_of_exactPairing C _ _ _ r₁ θ X (Xᘁ : C) _ f).trans
    (@ribbonTrace_eq_of_exactPairing C _ _ _ r₂ θ X (Xᘁ : C) _ f).symm

/-- Being a ribbon structure does not depend on the choice of the duals. -/
theorem isRibbon_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @IsRibbon C _ _ _ r₁ θ ↔ @IsRibbon C _ _ _ r₂ θ := by
  have key : ∀ r r' : RightRigidCategory C, @IsRibbon C _ _ _ r θ → @IsRibbon C _ _ _ r' θ := by
    intro r r' h
    let _ := r'
    exact ⟨h.1, fun X => rightAdjointMate_app_of_exactPairing θ X (Xᘁ : C)
      (@IsRibbon.whiskerRight_app_comp_evaluation C _ _ _ r θ h X (Xᘁ : C) _)⟩
  exact ⟨key r₁ r₂, key r₂ r₁⟩

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The dimension scalar of an object does not depend on the choice of the duals. -/
theorem ribbonScalarDim_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    @ribbonScalarDim k _ C _ _ _ _ _ r₁ θ X = @ribbonScalarDim k _ C _ _ _ _ _ r₂ θ X := by
  unfold ribbonScalarDim ribbonDim
  rw [ribbonTrace_eq_of_rightRigid r₁ r₂]

/-- Being pre-modular does not depend on the choice of the duals. -/
theorem isPremodular_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @IsPremodular k _ C _ _ _ _ _ r₁ θ ↔ @IsPremodular k _ C _ _ _ _ _ r₂ θ :=
  and_congr_right fun _ => isRibbon_iff_of_rightRigid r₁ r₂ θ

/-- The Gauss sums do not depend on the choice of the duals. -/
theorem gaussSum_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) :
    @gaussSum k _ C _ _ _ _ _ r₁ θ ε = @gaussSum k _ C _ _ _ _ _ r₂ θ ε := by
  have hA : @gaussSumAux k _ C _ _ _ _ _ r₁ θ ε = @gaussSumAux k _ C _ _ _ _ _ r₂ θ ε := by
    unfold gaussSumAux
    simp only [ribbonScalarDim_eq_of_rightRigid k r₁ r₂]
  by_cases h : @IsPremodular k _ C _ _ _ _ _ r₁ θ
  · have h' := (isPremodular_iff_of_rightRigid k r₁ r₂ θ).1 h
    unfold gaussSum
    rw [ite_eq_left h, ite_eq_left h', hA]
  · have h' := fun h₂ => h ((isPremodular_iff_of_rightRigid k r₁ r₂ θ).2 h₂)
    unfold gaussSum
    rw [ite_eq_right h, ite_eq_right h']

/-- The dimension of the category does not depend on the choice of the duals. -/
theorem premodularDim_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @premodularDim k _ C _ _ _ _ _ r₁ θ = @premodularDim k _ C _ _ _ _ _ r₂ θ := by
  have hA : @premodularDimAux k _ C _ _ _ _ _ r₁ θ = @premodularDimAux k _ C _ _ _ _ _ r₂ θ := by
    unfold premodularDimAux
    simp only [ribbonScalarDim_eq_of_rightRigid k r₁ r₂]
  by_cases h : @IsPremodular k _ C _ _ _ _ _ r₁ θ
  · have h' := (isPremodular_iff_of_rightRigid k r₁ r₂ θ).1 h
    unfold premodularDim
    rw [ite_eq_left h, ite_eq_left h', hA]
  · have h' := fun h₂ => h ((isPremodular_iff_of_rightRigid k r₁ r₂ θ).2 h₂)
    unfold premodularDim
    rw [ite_eq_right h, ite_eq_right h']

end RightRigid

section RightRigidComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C]

/-- Positivity of a twist does not depend on the choice of the duals. -/
theorem isPositiveTwist_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @IsPositiveTwist ℂ _ C _ _ _ _ _ r₁ (RingHom.id ℂ) θ ↔
      @IsPositiveTwist ℂ _ C _ _ _ _ _ r₂ (RingHom.id ℂ) θ := by
  unfold IsPositiveTwist
  simp only [ribbonScalarDim_eq_of_rightRigid ℂ r₁ r₂, isPremodular_iff_of_rightRigid ℂ r₁ r₂]

/-- The multiplicative central charge does not depend on the choice of the duals. -/
theorem centralCharge_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @centralCharge ℂ _ C _ _ _ _ _ r₁ (RingHom.id ℂ) θ =
      @centralCharge ℂ _ C _ _ _ _ _ r₂ (RingHom.id ℂ) θ := by
  rw [@centralCharge_id C _ _ _ _ _ r₁ θ, @centralCharge_id C _ _ _ _ _ r₂ θ,
    gaussSum_eq_of_rightRigid ℂ r₁ r₂, premodularDim_eq_of_rightRigid ℂ r₁ r₂]

end RightRigidComplex

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Proposition 8.15.4 of Etingof–Gelaki–Nikshych–Ostrik: in a modular category over an
algebraically closed field the product of the two Gauss sums is the dimension of the category,
`τ⁺ τ⁻ = dim C`. -/
theorem IsModular.gaussSum_mul_gaussSum {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ := by
  classical
  rw [h.1.gaussSum_eq, h.1.gaussSum_eq]
  have := h.1.1
  have hr : IsRibbon θ := h.1.2
  obtain ⟨hfin, -⟩ := h.2
  have := Fintype.ofFinite (SimpleClass C)
  have hdet : IsUnit (sMatrix k θ).det := h.isUnit_det_sMatrix k
  rw [gaussSumAux_eq_sum, gaussSumAux_eq_sum, h.1.premodularDim_eq_sum k]
  simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg]
  exact ModularData.gaussSum_mul_gaussSum (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    hdet (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
    (hr.1.twistScalar_mul_twistScalar_mul_sMatrix k)
    (hr.1.twistScalar_unit_out k) (twistScalar_out_ne_zero k θ)

/-- In a modular category with `n` classes of simple objects, the Gauss sum `τ⁻` satisfies
`(τ⁻)^(4n) = dim(C)^(2n) · det(T)^12`, where `T` is the diagonal matrix of the inverse twists:
take determinants in the two relations `(S T)^3 = τ⁻ S^2` and `S^4 = dim(C)^2` of the modular
group. -/
theorem IsModular.gaussSum_neg_one_pow [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    gaussSum k θ (-1) ^ (4 * Fintype.card (SimpleClass C)) =
      premodularDim k θ ^ (2 * Fintype.card (SimpleClass C)) * (tMatrix k θ).det ^ 12 := by
  have h3 := congrArg Matrix.det (h.sMatrix_mul_tMatrix_pow_three k)
  have h4 := congrArg Matrix.det (h.sMatrix_pow_four k)
  rw [Matrix.det_pow, Matrix.det_mul, Matrix.det_smul, Matrix.det_pow] at h3
  rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one] at h4
  have hS : (sMatrix k θ).det ≠ 0 := (h.isUnit_det_sMatrix k).ne_zero
  have h5 : (sMatrix k θ).det * (tMatrix k θ).det ^ 3 =
      gaussSum k θ (-1) ^ Fintype.card (SimpleClass C) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hS)
    linear_combination h3
  calc gaussSum k θ (-1) ^ (4 * Fintype.card (SimpleClass C))
      = (gaussSum k θ (-1) ^ Fintype.card (SimpleClass C)) ^ 4 := by rw [mul_comm, pow_mul]
    _ = (sMatrix k θ).det ^ 4 * (tMatrix k θ).det ^ 12 := by rw [← h5]; ring
    _ = premodularDim k θ ^ (2 * Fintype.card (SimpleClass C)) * (tMatrix k θ).det ^ 12 := by
        rw [h4, ← pow_mul]

/-- In a pre-modular category over an algebraically closed field of characteristic zero the
determinant of the T-matrix, the product of the inverse twists, is a root of unity (by Vafa's
theorem). -/
theorem IsPremodular.isOfFinOrder_det_tMatrix [CharZero k] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    IsOfFinOrder (tMatrix k θ).det := by
  rw [tMatrix, Matrix.det_diagonal]
  have key : ∀ s : Finset (SimpleClass C),
      IsOfFinOrder (∏ a ∈ s, (twistScalar k θ a.out)⁻¹) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      refine Commute.isOfFinOrder_mul (Commute.all _ _) ?_ ih
      obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_twistScalar k a)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, hx, inv_one]⟩
  exact key _

omit [IsAlgClosed k] in
/-- The dimension of an object `X` whose endomorphisms are scalars, in a tensor category, is the
twist scalar of `X` times a factor that does not depend on the twist: the scalar of the quantum
trace of the Drinfeld morphism of `X`. -/
theorem ribbonScalarDim_eq_twistScalar_mul [IsTensor k C] (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) :
    ribbonScalarDim k θ X =
      twistScalar k θ X * endScalar k (quantumTraceB (drinfeldMorphism X)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : ribbonDim θ X = twistScalar k θ X • quantumTraceB (drinfeldMorphism X) := by
    rw [ribbonDim, ribbonTrace, Category.id_comp, ← twistScalar_smul_id k θ hX,
      Linear.smul_comp, Category.id_comp]
    unfold quantumTraceB
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rw [ribbonScalarDim, h1]
  exact endScalar_smul (IsTensor.unit_end (k := k) (C := C)) _ _

end Modular

section ModularComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For a positive twist on a category with finitely many classes of simple objects, and at
least one, the sum of the squares of the dimensions is a positive real number. -/
theorem IsPositiveTwist.exists_premodularDim_eq {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPositiveTwist (RingHom.id ℂ) θ) [Finite (SimpleClass C)] [Nonempty (SimpleClass C)] :
    ∃ r : ℝ, 0 < r ∧ premodularDim ℂ θ = (r : ℂ) := by
  choose r hr hd using ((isPositiveTwist_id_iff θ).1 h).2
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine ⟨∑ a, r a ^ 2, Finset.sum_pos (fun a _ => pow_pos (hr a) 2) Finset.univ_nonempty, ?_⟩
  rw [h.1.premodularDim_eq_sum ℂ, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [hd a, Complex.ofReal_pow]

/-- The multiplicative central charge of a modular category over `ℂ` whose simple objects have
positive dimensions is a root of unity. -/
theorem IsModular.isOfFinOrder_centralCharge {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ)
    (hpos : IsPositiveTwist (RingHom.id ℂ) θ) : IsOfFinOrder (centralCharge (RingHom.id ℂ) θ) := by
  classical
  have := h.1.1
  obtain ⟨hfin, -⟩ := h.2
  have := Fintype.ofFinite (SimpleClass C)
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit ℂ C⟩
  obtain ⟨r, hr, hD⟩ := hpos.exists_premodularDim_eq
  have hn : 0 < Fintype.card (SimpleClass C) := Fintype.card_pos
  have h0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact h0.ne'
  have hs2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = premodularDim ℂ θ := by
    rw [hD, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  have h1 : (gaussSum ℂ θ (-1) / (Real.sqrt r : ℝ)) ^ (4 * Fintype.card (SimpleClass C)) =
      (tMatrix ℂ θ).det ^ 12 := by
    rw [div_pow, h.gaussSum_neg_one_pow ℂ, ← hs2, ← pow_mul,
      show 2 * (2 * Fintype.card (SimpleClass C)) = 4 * Fintype.card (SimpleClass C) by ring,
      mul_div_assoc, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have h2 : IsOfFinOrder (gaussSum ℂ θ (-1) / (Real.sqrt r : ℝ)) :=
    IsOfFinOrder.of_pow (n := 4 * Fintype.card (SimpleClass C))
      (by rw [h1]; exact (h.1.isOfFinOrder_det_tMatrix ℂ).pow) (by omega)
  have h3 : centralCharge (RingHom.id ℂ) θ * (gaussSum ℂ θ (-1) / (Real.sqrt r : ℝ)) = 1 := by
    rw [centralCharge_id, hD, Complex.ofReal_re, div_mul_div_comm, h.gaussSum_mul_gaussSum ℂ,
      ← hs2,
      sq, div_self (mul_ne_zero hs hs)]
  obtain ⟨m, hm, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp h2
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  have := congrArg (· ^ m) h3
  simpa [mul_pow, hx] using this

/-- Two ribbon structures of a braided fusion category over `ℂ` that both give every simple
object a positive dimension have the same twist on the chosen representative of every class of
simple objects: the two twists are roots of unity (Vafa's theorem) and their quotient is the
quotient of the two dimensions, a positive real number. -/
theorem IsPositiveTwist.twistScalar_out_eq {θ θ' : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ)
    (h' : IsPremodular ℂ θ') (hp : IsPositiveTwist (RingHom.id ℂ) θ)
    (hp' : IsPositiveTwist (RingHom.id ℂ) θ') (a : SimpleClass C) :
    twistScalar ℂ θ a.out = twistScalar ℂ θ' a.out := by
  have := h.1
  have hX := IsLocallyFinite.bijective_algebraMap_end ℂ a.out
  obtain ⟨r, hr, hd⟩ := ((isPositiveTwist_id_iff θ).1 hp).2 a
  obtain ⟨r', hr', hd'⟩ := ((isPositiveTwist_id_iff θ').1 hp').2 a
  rw [ribbonScalarDim_eq_twistScalar_mul ℂ θ hX] at hd
  rw [ribbonScalarDim_eq_twistScalar_mul ℂ θ' hX] at hd'
  have ht : ‖twistScalar ℂ θ a.out‖ = 1 := (h.isOfFinOrder_twistScalar ℂ a).norm_eq_one
  have ht' : ‖twistScalar ℂ θ' a.out‖ = 1 := (h'.isOfFinOrder_twistScalar ℂ a).norm_eq_one
  have key : twistScalar ℂ θ' a.out * (r : ℂ) = twistScalar ℂ θ a.out * (r' : ℂ) := by
    rw [← hd, ← hd']; ring
  have hrr : r = r' := by
    have := congrArg norm key
    rwa [norm_mul, norm_mul, ht, ht', one_mul, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at this
  rw [hrr] at key
  have hr0 : (r' : ℂ) ≠ 0 := by rw [Ne, Complex.ofReal_eq_zero]; exact hr'.ne'
  exact (mul_right_cancel₀ hr0 key).symm

/-- **A positive ribbon structure is unique**: two ribbon structures of a braided fusion
category over `ℂ` that both give every simple object a positive dimension are equal. -/
theorem IsPositiveTwist.eq_of_isPremodular {θ θ' : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ)
    (h' : IsPremodular ℂ θ') (hp : IsPositiveTwist (RingHom.id ℂ) θ)
    (hp' : IsPositiveTwist (RingHom.id ℂ) θ') : θ = θ' := by
  have := h.1
  have hsimple : ∀ (S : C) [Simple S], θ.hom.app S = θ'.hom.app S := by
    intro S _
    have hS := IsLocallyFinite.bijective_algebraMap_end ℂ S
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
    rw [← twistScalar_smul_id ℂ θ hS, ← twistScalar_smul_id ℂ θ' hS,
      ← twistScalar_eq_of_iso ℂ θ e, ← twistScalar_eq_of_iso ℂ θ' e,
      hp.twistScalar_out_eq h h' hp']
  ext X
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple ℂ X
  have hpt : θ.hom.app b.pt = θ'.hom.app b.pt := by
    have key : ∀ η : 𝟭 C ≅ 𝟭 C,
        η.hom.app b.pt = ∑ j, b.π j ≫ η.hom.app (S j) ≫ b.ι j := by
      intro η
      calc η.hom.app b.pt = (∑ j, b.π j ≫ b.ι j) ≫ η.hom.app b.pt := by
            rw [IsBilimit.total hb, Category.id_comp]
        _ = ∑ j, b.π j ≫ η.hom.app (S j) ≫ b.ι j := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Category.assoc]
            congr 1
            exact η.hom.naturality (b.ι j)
    rw [key θ, key θ']
    exact Finset.sum_congr rfl fun j _ => by have := hS j; rw [hsimple (S j)]
  have hnat : ∀ η : 𝟭 C ≅ 𝟭 C, η.hom.app X = e.hom ≫ η.hom.app b.pt ≫ e.inv := by
    intro η
    have := η.hom.naturality e.hom
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← Category.assoc, this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hnat θ, hnat θ', hpt]

end ModularComplex

end TensorCat
