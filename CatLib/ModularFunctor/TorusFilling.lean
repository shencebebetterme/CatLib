/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:37:33 +08:00
-/
module

public import CatLib.Modular.PrimitiveSlope
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Partial filling in the simple-label coordinates of tori

For each filled torus the gluing map transports the vacuum vector.
Contracting with the product of these vectors decreases the squared
norm of any boundary state. The resulting squared norm is independent
of the lift and of all choices of longitudes and slope orientations.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open Matrix CategoryTheory FusionCenter
open scoped MatrixGroups InnerProductSpace Classical

section Transport
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Product of the columns selected by the vacuum label. -/
def transportedVacuum (u : I) (M : J → Matrix I I ℂ) : EuclideanSpace ℂ (J → I) :=
  WithLp.toLp 2 fun x => ∏ j, M j (x j) u

theorem norm_transportedVacuum (u : I) {M : J → Matrix I I ℂ}
    (h : ∀ j, M j ∈ unitaryGroup I ℂ) : ‖transportedVacuum u M‖ = 1 := by
  have hcol (j : J) : ∑ i, ‖M j i u‖ ^ 2 = 1 := by
    have he := congrArg (fun A : Matrix I I ℂ => A u u) (mem_unitaryGroup_iff'.mp (h j))
    simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      one_apply_eq, ← Complex.ofReal_sum] at he
    exact_mod_cast he
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show (2 : ℕ) ≠ 0 by decide)).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  change (∑ x : J → I, ‖∏ j, M j (x j) u‖ ^ 2) = _
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (j : J) (i : I) => ‖M j i u‖ ^ 2)]
  simp [hcol]

end Transport

section Contraction
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype K]

/-- Contract the first factor in the boundary state against `u`.
The label `k` ranges over colours of the remaining components. -/
def partialPairing (u : E) (f : K → E) : EuclideanSpace ℂ K :=
  WithLp.toLp 2 fun k => ⟪u, f k⟫_ℂ

theorem partialPairing_norm_sq_le {u : E} (hu : ‖u‖ = 1) (f : K → E) :
    ‖partialPairing u f‖ ^ 2 ≤ ∑ k, ‖f k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  change ‖⟪u, f k⟫_ℂ‖ ≤ ‖f k‖
  simpa [hu] using norm_inner_le_norm u (f k)

theorem partialPairing_norm_sq_eq_iff {u : E} (hu : ‖u‖ = 1) (f : K → E) :
    ‖partialPairing u f‖ ^ 2 = ∑ k, ‖f k‖ ^ 2 ↔ ∀ k, ∃ c : ℂ, f k = c • u := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ k, ‖⟪u, f k⟫_ℂ‖ ^ 2) = _ ↔ _
  have hle k : ‖⟪u, f k⟫_ℂ‖ ^ 2 ≤ ‖f k‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa [hu] using norm_inner_le_norm u (f k)) _
  rw [Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)]
  simp only [Finset.mem_univ, forall_const, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine forall_congr' fun k => ?_
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  have he : ‖⟪u, f k⟫_ℂ‖ = ‖u‖ * ‖f k‖ ↔ u = 0 ∨ ∃ c : ℂ, f k = c • u :=
    (norm_inner_eq_norm_tfae ℂ u (f k)).out 1 3
  simpa only [hu, one_mul, or_iff_right hn] using he

end Contraction

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) ℂ)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver ℂ r hm)
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ

/-- Fill a finite collection of tori in simple-label coordinates. -/
def fillTori (A : J → SL(2, ℤ)) (f : K → EuclideanSpace ℂ (J → L)) : EuclideanSpace ℂ K :=
  partialPairing (transportedVacuum u fun j => (ρ (A j)).val) f

omit [Fintype K] [BraidedCategory C] in
/-- The unmodified filling picks out the coefficient with all colours equal to
the tensor unit. -/
theorem fillTori_one (f : K → EuclideanSpace ℂ (J → L)) (k : K) :
    fillTori ρ (fun _ => 1) f k = f k (fun _ => u) := by
  have h : transportedVacuum u (fun _ : J => (ρ 1).val) =
      EuclideanSpace.single (fun _ => u) (1 : ℂ) := by
    ext x
    change (∏ j, (ρ 1).val (x j) u) = _
    rw [map_one, Units.val_one, PiLp.single_apply]
    by_cases hx : x = fun _ => u
    · subst x; simp
    rw [ite_eq_right_iff.mpr (fun h => (hx h).elim)]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  change ⟪transportedVacuum u (fun _ : J => (ρ 1).val), f k⟫_ℂ = _
  rw [h, EuclideanSpace.inner_single_left, map_one, one_mul]

include hρ

/-- The squared norm cannot increase, at arbitrary slopes and for any lift. -/
theorem fillTori_norm_sq_le (A : J → SL(2, ℤ)) (f : K → EuclideanSpace ℂ (J → L)) :
    ‖fillTori ρ A f‖ ^ 2 ≤ ∑ k, ‖f k‖ ^ 2 :=
  partialPairing_norm_sq_le (norm_transportedVacuum u
    (fun j => ribbon_linearLift_unitary r hm ρ hρ (A j))) f

omit [Fintype K] in
/-- The filled vector is independent up to a phase of the lift of the
projective action and of the gluing matrices for fixed unoriented slopes. -/
theorem fillTori_sameSlope (σ : SL(2, ℤ) →* GL L ℂ)
    (hσ : ProjGenLinGroup.mk.comp σ = ribbonProjectiveRepresentationOver ℂ r hm)
    {A B : J → SL(2, ℤ)} (h : ∀ j, SameSlope (A j) (B j)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ f : K → EuclideanSpace ℂ (J → L),
      fillTori σ B f = z • fillTori ρ A f := by
  choose a ha using fun j => vacuumColumn_sameSlope r hm ρ hρ σ hσ (h j)
  let c := ∏ j, a j
  let v := transportedVacuum u (fun j => (ρ (A j)).val)
  let w := transportedVacuum u (fun j => (σ (B j)).val)
  have hw : w = c • v := by
    ext x
    change (∏ j, (σ (B j)).val (x j) u) = c * ∏ j, (ρ (A j)).val (x j) u
    simp_rw [ha, Finset.prod_mul_distrib]
    rfl
  have hn : ‖v‖ = 1 := norm_transportedVacuum _ fun j => ribbon_linearLift_unitary r hm ρ hρ (A j)
  have hn' : ‖w‖ = 1 := norm_transportedVacuum _ fun j => ribbon_linearLift_unitary r hm σ hσ (B j)
  rw [hw, norm_smul, hn, mul_one] at hn'
  refine ⟨star c, by simpa using hn', fun f => ?_⟩
  ext k
  change ⟪w, f k⟫_ℂ = star c * ⟪v, f k⟫_ℂ
  rw [hw, inner_smul_left]
  rfl

omit hρ in
/-- For any primitive slopes there is a unique squared norm satisfying the
filling formula for every lift and every choice of gluing matrices.
The upper bound uses all simple colours before filling. -/
theorem existsUnique_fillTori_norm_sq (p q : J → ℤ) (hc : ∀ j, IsCoprime (p j) (q j))
    (f : K → EuclideanSpace ℂ (J → L)) :
    ∃! t : ℝ, 0 ≤ t ∧ t ≤ ∑ k, ‖f k‖ ^ 2 ∧
      ∀ σ : SL(2, ℤ) →* GL L ℂ,
        ProjGenLinGroup.mk.comp σ = ribbonProjectiveRepresentationOver ℂ r hm →
        ∀ B : J → SL(2, ℤ), (∀ j, (B j 0 0 = p j ∧ B j 1 0 = q j) ∨
          (B j 0 0 = -p j ∧ B j 1 0 = -q j)) → ‖fillTori σ B f‖ ^ 2 = t := by
  obtain ⟨τ, hτ⟩ := ModularGroup.exists_mk_comp_eq (ribbonProjectiveRepresentationOver ℂ r hm)
  choose A hA hA' using fun j => (hc j).exists_SL2_col 0
  refine ⟨‖fillTori τ A f‖ ^ 2, ⟨sq_nonneg _, fillTori_norm_sq_le r hm τ hτ A f,
    fun σ hσ B hB => ?_⟩, fun t ht => ?_⟩
  · have hs (j : J) : SameSlope (A j) (B j) := by
      unfold SameSlope
      rcases hB j with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (fun i => by fin_cases i <;> simp [h, h', hA, hA'])
      · exact Or.inr (fun i => by fin_cases i <;> simp [h, h', hA, hA'])
    obtain ⟨z, hz, he⟩ := fillTori_sameSlope (K := K) r hm τ hτ σ hσ hs
    rw [he, norm_smul, hz, one_mul]
  · exact (ht.2.2 τ hτ A fun j => Or.inl ⟨hA j, hA' j⟩).symm

end CatLib.ModularFunctor
