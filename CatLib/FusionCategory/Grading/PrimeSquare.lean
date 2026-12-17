/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:33:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.TensorCategory.Crossed.Faithful

/-! # Fusion categories of prime-square dimension (EGNO 9.14.9)

When the neutral component is pointed, any two simple objects in the
same component differ by tensoring with a neutral invertible object.
Consequently each component contributes its rank times a single squared
FP dimension. For a grading of order p in dimension p², this square
is either 1 or p.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section Components
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {G : Type*} [Group G] (d : FusionGrading k C G)

/-- Translate a simple object to any other simple object of the same degree
by a neutral invertible object. -/
theorem exists_neutral_tensor (inv : ∀ j, d.degree j = 1 → IsTensorInvertible j.rep)
    (i l : SimpleClass C) (h : d.degree i = d.degree l) :
    ∃ j, d.degree j = 1 ∧ Nonempty (l.rep ≅ j.rep ⊗ i.rep) := by
  let B := fusionBasedRingData (C := C) k
  obtain ⟨j,hj⟩ := ((B.isTransitive_of_unital (fusionBasedRingData_isFusion k).2) i l).2
  have e := d.mul_degree j i l hj
  rw [← h] at e
  have one : d.degree j = 1 := mul_right_cancel (b := d.degree i) (by simpa using e.symm)
  let := (inv j one).isEquivalence_tensorLeft
  let : Simple (j.rep ⊗ i.rep) := simple_obj (tensorLeft j.rep) i.rep
  obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k j i l).mp hj
  let := isIso_of_hom_simple hf
  exact ⟨j,one,⟨asIso f⟩⟩

/-- The dimension of a homogeneous component with pointed neutral part. -/
theorem componentFPDim_eq_card_mul_sq (inv : ∀ j, d.degree j = 1 → IsTensorInvertible j.rep)
    (i : SimpleClass C) : (fusionBasedRingData k).componentFPDim d (d.degree i) =
      ((Finset.univ.filter fun j => d.degree j = d.degree i).card : ℝ) * fusionFPDim k i.rep ^ 2 := by
  have same (j : SimpleClass C) (eq : d.degree j = d.degree i) :
      fusionFPDim k j.rep = fusionFPDim k i.rep := by
    obtain ⟨l,one,⟨e⟩⟩ := d.exists_neutral_tensor inv i j eq.symm
    rw [fusionFPDim_iso k e,fusionFPDim_tensor,fusionFPDim_rep_of_invertible k l (inv l one),one_mul]
  rw [BasedRingData.componentFPDim,← Finset.sum_filter,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← same j (Finset.mem_filter.mp hj).2,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  rfl

end Components

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {p : ℕ} (hp : p.Prime) (dim : fusionGlobalFPDim (C := C) ℂ = ((p^2 : ℕ) : ℝ))

include hp dim

/-- All squared simple dimensions in dimension p² are 1 or p. -/
theorem simple_sq_of_prime_square (i : SimpleClass C) :
    fusionFPDim ℂ i.rep ^ 2 = 1 ∨ fusionFPDim ℂ i.rep ^ 2 = (p : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,faithful⟩ := exists_prime_grading hp (by decide : 2 ≠ 0) dim
  let S := d.neutralClasses
  let := S.fusionCategory
  let := SimpleClass.fintype ℂ S.Category
  have total := d.faithful_iff_fpDim.mp faithful
  rw [dim,Nat.cast_pow,sq] at total
  simp only [Fintype.card_multiplicative,ZMod.card] at total
  have eq : S.fpDim = (p : ℝ) := (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) total).symm
  have pointed := pointed_of_prime_globalFPDim (C := S.Category) hp eq
  have inv (j : SimpleClass C) (hj : d.degree j = 1) : IsTensorInvertible j.rep := by
    let x := S.simpleEquiv.symm ⟨j,hj⟩
    have hx := fusionFPDim_rep_of_invertible ℂ x (pointed _ inferInstance)
    rw [S.fpDim_obj] at hx
    have e := S.underlyingRepIso x
    rw [show S.simpleEquiv x = ⟨j,hj⟩ from S.simpleEquiv.apply_symm_apply _] at e
    apply tensorInvertible_of_fusionFPDim_sq ℂ
    rw [fusionFPDim_iso ℂ e,hx,one_pow]
  let B := fusionBasedRingData (C := C) ℂ
  have component := (B.componentFPDim_eq_neutral d (fusionBasedRingData_isFusion ℂ).2 faithful
    (d.degree i)).trans (d.fpDim_neutralClasses.symm.trans eq)
  rw [d.componentFPDim_eq_card_mul_sq inv i] at component
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := ⟨(p^2 : ℕ),by exact_mod_cast dim⟩
  obtain ⟨m,hm,dm⟩ := weak.simple_fpDim_sqrt ℂ i.rep
  rw [dm,Real.sq_sqrt (Nat.cast_nonneg _)] at component ⊢
  norm_cast at component
  rcases (Nat.dvd_prime hp).mp (Dvd.intro_left _ component : m ∣ p) with one | prime
  · left; exact_mod_cast one
  · right; exact_mod_cast prime

/-- An integral complex fusion category of dimension p² is pointed. In
particular the representation category of a semisimple Hopf algebra is
never an exception, even when p = 2. -/
theorem pointed_of_integral_prime_square (integral : IsIntegralFusion (C := C) ℂ) :
    IsPointedTensorCategory (C := C) := by
  intro X simple
  let i := SimpleClass.of X
  have dimone : fusionFPDim ℂ i.rep ^ 2 = 1 := by
    rcases simple_sq_of_prime_square hp dim i with one | eq
    · exact one
    obtain ⟨z,hz⟩ := integral i.rep
    have zpos : 0 < z := by exact_mod_cast (hz ▸ fusionFPDim_rep_pos ℂ i)
    let n := z.toNat
    have hn : ((n : ℕ) : ℤ) = z := Int.toNat_of_nonneg zpos.le
    have bad : n^2 = p := by
      rw [hz,← hn] at eq
      exact_mod_cast eq
    exact False.elim ((Nat.Prime.not_prime_pow (x := n) (by decide : 2 ≤ 2)) (bad ▸ hp))
  obtain ⟨Y,⟨l⟩,⟨r⟩⟩ := tensorInvertible_of_fusionFPDim_sq ℂ i dimone
  let e := SimpleClass.repOfIso X
  exact ⟨Y,⟨whiskerRightIso e.symm Y ≪≫ l⟩,⟨whiskerLeftIso Y e.symm ≪≫ r⟩⟩

/-- EGNO 9.14.9 over ℂ for every odd prime. -/
theorem pointed_of_odd_prime_square (odd : Odd p) : IsPointedTensorCategory (C := C) :=
  pointed_of_integral_prime_square hp dim
    (isIntegralFusion_of_odd_globalFPDim ℂ (n := (p^2 : ℕ)) (by exact_mod_cast odd.pow) (by exact_mod_cast dim))

end CatLib.FusionGrading

