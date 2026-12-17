/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:48:59 +08:00
-/
module

public import CatLib.TensorCategory.RegularImage
public import CatLib.CategoryTheory.LinearAdjunction
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Categorical freeness for dominant quasi-tensor functors (EGNO 6.2.2–5)

The dimension ratio is the coefficient at the unit. Adjunction identifies
the weight on an arbitrary object with the dimension of its right adjoint.
In the integral case the regular objects are actual sums of projective covers.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiTensorStructure

open CategoryTheory Limits MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    {F : C ⥤ D} [F.Additive] (q : QuasiTensorStructure k F)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass D
local notation "dC" => dimensionCharacter (C := C) k
local notation "dD" => dimensionCharacter (C := D) k
local notation "ratio" => FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D

include q

/-- EGNO 6.2.2. Evaluate the regular image on the tensor unit. Each summand
is a simple dimension times the multiplicity of the target unit cover. -/
theorem dimensionRatio_eq_sum [Fintype I] (P : SimpleProjectiveCovers C)
    (dom : IsDominant F) :
    ratio = ∑ i : I, P.fpDim k i.rep * (Module.finrank k (F.obj (P.obj i) ⟶ 𝟙_ D) : ℝ) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite J
  have h := q.regularWeight_eq k P dom (𝟙_ D)
  rw [of_unit, map_one, mul_one] at h
  simp only [P.fpDim_eq_dimensionCharacter k]
  exact h.symm

/-- The unit term in the sum of EGNO 6.2.2 contributes at least one. -/
theorem one_le_dimensionRatio (dom : IsDominant F) : 1 ≤ ratio := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite I
  let P := SimpleProjectiveCovers.choose k C
  have := RingCategory.simpleUnit (C := C) k
  have := RingCategory.simpleUnit (C := D) k
  let u := SimpleClass.of (𝟙_ C)
  have eu := SimpleClass.repOfIso (𝟙_ C)
  have unit : P.fpDim k u.rep = 1 := by
    rw [P.fpDim_eq_dimensionCharacter k, of_iso eu, of_unit, map_one]
  have seq := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (P.π u))
    (inferInstanceAs (Mono (kernel.ι (P.π u)))) (P.isCover u).epi
  have : Epi (F.map (P.π u)) := (q.exactSeq _ seq).epi_g
  let f := F.map (P.π u) ≫ (F.mapIso eu).hom ≫ q.unitIso.inv
  have ep : Epi f := by unfold f; infer_instance
  have nz : f ≠ 0 := fun hf => Simple.not_isZero (𝟙_ D) (IsZero.of_epi_eq_zero _ hf)
  have : Nontrivial (F.obj (P.obj u) ⟶ 𝟙_ D) := ⟨f, 0, nz⟩
  rw [q.dimensionRatio_eq_sum k P dom]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : I =>
    P.fpDim k i.rep * (Module.finrank k (F.obj (P.obj i) ⟶ 𝟙_ D) : ℝ)) ?_ (Finset.mem_univ u))
  · rw [unit, one_mul]
    exact_mod_cast (show 1 ≤ Module.finrank k (F.obj (P.obj u) ⟶ 𝟙_ D) from Module.finrank_pos)
  · intro i _
    rw [P.fpDim_eq_dimensionCharacter k]
    exact mul_nonneg (fpDim_of_nonneg k _) (by positivity)

/-- The ratio is an algebraic integer even if neither category is integral. -/
theorem dimensionRatio_isIntegral (dom : IsDominant F) : IsIntegral ℤ ratio := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite I
  let P := SimpleProjectiveCovers.choose k C
  rw [q.dimensionRatio_eq_sum k P dom]
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ (isIntegral_natCast _)
  rw [P.fpDim_eq_dimensionCharacter k]
  exact (compositionPositiveBasis k).fpDim_integral (compositionPositiveBasis_isUnital k)
    (compositionPositiveBasis_isTransitive k) _

/-- EGNO 6.2.4. The linear adjunction identifies maps out of the image of
each projective cover with composition multiplicities of the right adjoint. -/
theorem rightAdjointDimension (dom : IsDominant F) {G : D ⥤ C} (adj : F ⊣ G) (Y : D) :
    FiniteTensorCategory.fpDim k (G.obj Y) = ratio * FiniteTensorCategory.fpDim k Y := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := q.linear
  let P := SimpleProjectiveCovers.choose k C
  let Q := SimpleProjectiveCovers.choose k D
  change P.fpDim k (G.obj Y) = ratio * Q.fpDim k Y
  rw [P.fpDim_eq_dimensionCharacter k, Q.fpDim_eq_dimensionCharacter k,
    ← q.regularWeight_eq k P dom]
  change (compositionPositiveBasis k).fpDim (of (G.obj Y)) = _
  rw [PositiveBasis.fpDim_eq_sum_coordinates]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (coordinates k (of (G.obj Y)) i : ℝ) * dC (compositionBasis k i) =
    dC (of i.rep) * (Module.finrank k (F.obj (P.obj i) ⟶ Y) : ℝ)
  rw [compositionBasis_apply, P.coordinates_eq_multiplicity k, Int.cast_natCast,
    SimpleProjectiveCovers.multiplicity, (LinearAdjunction.homEquiv k adj (P.obj i) Y).finrank_eq,
    mul_comm]

omit q [F.Additive] in
/-- If the source is integral then every Hom weight is a natural number. -/
private theorem weight_nat [Fintype I] (P : SimpleProjectiveCovers C)
    (h : P.IsIntegral k) (Y : D) :
    regularWeight k P F Y = ((∑ i : I, (h i).choose *
      Module.finrank k (F.obj (P.obj i) ⟶ Y) : ℕ) : ℝ) := by
  simp only [regularWeight, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← P.fpDim_eq_dimensionCharacter k]
  exact congrArg (· * (Module.finrank k (F.obj (P.obj i) ⟶ Y) : ℝ)) (h i).choose_spec

/-- In the integral case the dimension ratio is a positive integer. -/
theorem dimensionRatio_nat (dom : IsDominant F) (P : SimpleProjectiveCovers C)
    (h : P.IsIntegral k) : ∃ n : ℕ, 0 < n ∧ ratio = (n : ℝ) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have eq := q.regularWeight_eq k P dom (𝟙_ D)
  rw [of_unit, map_one, mul_one, weight_nat k P h] at eq
  have pos := q.one_le_dimensionRatio k dom
  rw [← eq] at pos
  exact ⟨_, by exact_mod_cast pos, eq.symm⟩

/-- EGNO 6.2.5, integrality. The target dimensions are rational by the
weight formula. Being positive algebraic integers, they are natural numbers. -/
theorem integral_of_dominant (dom : IsDominant F) (P : SimpleProjectiveCovers C)
    (Q : SimpleProjectiveCovers D) (h : P.IsIntegral k) : Q.IsIntegral k := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  obtain ⟨n, hn, er⟩ := q.dimensionRatio_nat k dom P h
  intro j
  let m := ∑ i : I, (h i).choose * Module.finrank k (F.obj (P.obj i) ⟶ j.rep)
  have he : (m : ℝ) = (n : ℝ) * dD (of j.rep) := by
    rw [← er, ← q.regularWeight_eq k P dom, weight_nat k P h]
  let r : ℚ := (m : ℚ) / n
  have er' : (r : ℝ) = dD (of j.rep) := by
    simp only [r, Rat.cast_div, Rat.cast_natCast]
    exact (div_eq_iff (by positivity : (n : ℝ) ≠ 0)).mpr (he.trans (mul_comm ..))
  have integral : IsIntegral ℤ r := by
    apply (isIntegral_ratCast_iff (K := ℝ)).mp
    rw [er']
    exact (compositionPositiveBasis k).fpDim_integral (compositionPositiveBasis_isUnital k)
      (compositionPositiveBasis_isTransitive k) _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  change (z : ℚ) = r at hz
  have ez : (z : ℝ) = dD (of j.rep) := by rw [← er', ← hz]; simp
  have pos : 0 ≤ (z : ℝ) := ez.symm ▸ fpDim_of_nonneg k j.rep
  have nn : 0 ≤ z := by exact_mod_cast pos
  refine ⟨z.toNat, ?_⟩
  rw [Q.fpDim_eq_dimensionCharacter k, ← ez]
  exact_mod_cast (Int.toNat_of_nonneg nn).symm

end CatLib.QuasiTensorStructure

namespace CatLib.SimpleProjectiveCovers
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] [Finite (SimpleClass C)]
    (P : SimpleProjectiveCovers C) (h : P.IsIntegral k)

/-- Realize the regular object in an integral category by taking as many
copies of each cover as the dimension of its simple top. -/
def integralRegularObject : C := P.biproduct fun i => (h i).choose

instance projective_integralRegularObject : Projective (P.integralRegularObject k h) :=
  projective_biproduct (fun a : (i : SimpleClass C) × Fin (h i).choose => P.obj a.1)

theorem integralRegularObject_multiplicity (j : SimpleClass C) :
    Module.finrank k (P.integralRegularObject k h ⟶ j.rep) = (h j).choose :=
  P.finrank_biproduct_hom_rep k (split_of_isAlgClosed C k) _ j

end CatLib.SimpleProjectiveCovers

namespace CatLib.QuasiTensorStructure
open CategoryTheory Limits MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    {F : C ⥤ D} [F.Additive] (q : QuasiTensorStructure k F)
    (P : SimpleProjectiveCovers C) (Q : SimpleProjectiveCovers D)
    (h : P.IsIntegral k)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass D
local notation "ratio" => FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D

omit [Fintype (SimpleClass D)] in
/-- Hom from the image of an actual regular object calculates the same
weight as the virtual formula of §6.2. -/
theorem integralRegularObject_weight (Y : D) :
    (Module.finrank k (F.obj (P.integralRegularObject k h) ⟶ Y) : ℝ) =
      regularWeight k P F Y := by
  let μ (i : I) := (h i).choose
  let V := fun a : (i : I) × Fin (μ i) => P.obj a.1
  have : PreservesBiproduct V F := preserves_family k F V
  let e : F.obj (P.integralRegularObject k h) ≅ ⨁ (F.obj ∘ V) := F.mapBiproduct V
  rw [weight_nat k P h, ((Linear.homCongr k e (Iso.refl Y)).trans
    (biproductHomLinearEquiv k (F.obj ∘ V) Y)).finrank_eq,
    Module.finrank_pi_fintype, Fintype.sum_sigma]
  apply congrArg Nat.cast
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ _ : Fin (μ i), Module.finrank k (F.obj (P.obj i) ⟶ Y)) = _
  simp [μ]

include q in
/-- EGNO 6.2.5, categorical freeness. The image of the actual regular
object is isomorphic to a biproduct of copies of the target regular object.
The number of copies is the positive integer ratio of the global dimensions. -/
theorem map_integralRegularObject (dom : IsDominant F) :
    ∃ n : ℕ, 0 < n ∧ ratio = (n : ℝ) ∧
      Nonempty (F.obj (P.integralRegularObject k h) ≅
        ⨁ fun _ : Fin n => Q.integralRegularObject k (q.integral_of_dominant k dom P Q h)) := by
  obtain ⟨n, hn, er⟩ := q.dimensionRatio_nat k dom P h
  let h' := q.integral_of_dominant k dom P Q h
  let T := F.obj (P.integralRegularObject k h)
  let V := fun _ : Fin n => Q.integralRegularObject k h'
  have := q.preservesProjectives_of_dominant k dom
  have : Projective T := F.projective_obj _
  have : Projective (⨁ V) := projective_biproduct V
  have dim (j : J) : Module.finrank k (T ⟶ j.rep) = Module.finrank k (⨁ V ⟶ j.rep) := by
    rw [(biproductHomLinearEquiv k V j.rep).finrank_eq, Module.finrank_pi_fintype]
    change _ = ∑ _ : Fin n, Module.finrank k (Q.integralRegularObject k h' ⟶ j.rep)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Q.integralRegularObject_multiplicity k h' j]
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, integralRegularObject_weight k P h, q.regularWeight_eq k P dom,
      er, ← Q.fpDim_eq_dimensionCharacter k]
    exact congrArg ((n : ℝ) * ·) (h' j).choose_spec
  let split := split_of_isAlgClosed D k
  refine ⟨n, hn, er, ⟨Q.decomposition k split T ≪≫ ?_ ≪≫ (Q.decomposition k split (⨁ V)).symm⟩⟩
  exact eqToIso (congrArg Q.biproduct (funext dim))

end CatLib.QuasiTensorStructure
