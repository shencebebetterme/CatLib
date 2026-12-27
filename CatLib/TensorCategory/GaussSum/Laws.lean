/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Equivalence.Ribbon
public import CatLib.TensorCategory.ModularRelations
public import CatLib.TensorCategory.TwistFiniteOrder
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
open CatLib
/-! # Gauss sums and central charges on a system of representatives; the phase of a class -/

universe w v u

section ChargePhase

open Complex Real

namespace CatLib.TensorCategory

end CatLib.TensorCategory

end ChargePhase

namespace CatLib.TensorCategory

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

end Embedding

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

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

/-- The unnormalized S-matrix is independent of the chosen right duals. -/
theorem sMatrix_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @sMatrix k _ C _ _ _ _ _ r₁ θ = @sMatrix k _ C _ _ _ _ _ r₂ θ := by
  ext i j
  unfold sMatrix sPairing
  rw [ribbonTrace_eq_of_rightRigid r₁ r₂]

/-- Modularity is independent of the chosen right duals. -/
theorem isModular_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @IsModular k _ C _ _ _ _ _ r₁ θ ↔ @IsModular k _ C _ _ _ _ _ r₂ θ := by
  unfold IsModular
  rw [isPremodular_iff_of_rightRigid k r₁ r₂, sMatrix_eq_of_rightRigid k r₁ r₂]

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

end RightRigid

section RightRigidComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C]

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
      fusionMultiplicity k x.rep y.rep z.rep) (dual := SimpleClass.dual k) (one := SimpleClass.unit C k)
    (d := fun x => ribbonScalarDim k θ x.rep) (θ := fun x => twistScalar k θ x.rep)
    hdet (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.rep y.rep z.rep)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (fun x => ribbonScalarDim_ne_zero k θ x.rep)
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
      IsOfFinOrder (∏ a ∈ s, (twistScalar k θ a.rep)⁻¹) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      refine Commute.isOfFinOrder_mul (Commute.all _ _) ?_ ih
      obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_twistScalar k a)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, hx, inv_one]⟩
  exact key _

end Modular

section ModularComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

end ModularComplex

end CatLib.TensorCategory
