/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:19:01 +08:00
-/
module

public import CatLib.FusionCategory.Signature.FermionicRows
public import CatLib.FusionCategory.Signature.Higher
public import CatLib.NumberTheory.CommutingOrbit
public import CatLib.Modular.GaloisPermutation
public import CatLib.FusionCategory.Fermionic.SuperCenter
public import CatLib.FusionCategory.Witt.Positive
public import CatLib.FusionCategory.Dimension.SphericalPerronField

/-! # Cyclotomicity in the modular and super-modular cases -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "u" => fusionUnitClass (C := C) ℂ

/-- Lemma 2.2(1). Each orbit of the transparent fermion contributes one row. -/
theorem signed_permutation (B : Fermionic.Sector r) (σ : ℂ ≃+* ℂ)
    {z : ℂ} (sq : z^2 = D) :
    ∃ π : Equiv.Perm B.Label, ∃ ε : B.Label → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i j, σ (S i.val j / z) = ε i * (S (π i).val j / z) := by
  choose f ε h using fun i : B.Label => B.signed_row σ sq i.val
  have nz : z ≠ 0 := by
    apply ne_of_apply_ne (fun x : ℂ => x^2)
    rw [sq, B.scale_sq,zero_pow (by decide : 2 ≠ (0:ℕ))]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ B.scale_ne)
  have inj : Function.Injective f := by
    intro i j e
    let v (a : B.Label) := σ.symm (S (f j).val a.val / z)
    have col (k : B.Label) (hk : f k = f j) (a : B.Label) :
        B.reduced k a = z * σ.symm (ε k) * v a := by
      have rel := (h k).2 a.val
      rw [hk] at rel
      unfold v
      rw [mul_assoc,← map_mul,← rel,σ.symm_apply_apply,mul_div_cancel₀ _ nz]
      rfl
    exact eq_of_rows_on_line B.invertible (col i e) (col j rfl)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    ε,fun i => (h i).1,fun i => (h i).2⟩

omit [Fintype (SimpleClass C)] in
/-- Only the vacuum row is needed to make the orbit of the normalization commute. -/
theorem orbit_of_vacuum {z : ℂ} (move : ∀ σ : ℂ ≃+* ℂ, ∃ i : L, ∃ e : ℂ,
    (e = 1 ∨ e = -1) ∧ ∀ j, σ (S u j / z) = e * (S i j / z)) : CommutingOrbit z := by
  intro σ τ
  obtain ⟨i,a,sa,ha⟩ := move σ
  obtain ⟨j,b,sb,hb⟩ := move τ
  have fa : τ a = a := by rcases sa with e|e <;> simp [e]
  have fb : σ b = b := by rcases sb with e|e <;> simp [e]
  have h : σ (τ (S u u / z)) = τ (σ (S u u / z)) := by
    rw [hb,ha,map_mul,map_mul,fa,fb,sMatrix_swap r j u,sMatrix_swap r i u,ha,hb,
      sMatrix_swap r j i,mul_left_comm]
  simpa only [sMatrix_vacuum_over,ribbonDimension_vacuum_over,one_div,map_inv₀,inv_inj] using h

theorem nd_orbit (hm : r.IsModular ℂ) : CommutingOrbit (root (intrinsic C)) := by
  refine orbit_of_vacuum (r := r) fun σ => ?_
  have e := (positive C).sq.trans (dim_eq r)
  obtain ⟨π,ε,sgn,col⟩ := ribbon_galois_signed_permutation ℂ r hm e σ
  refine ⟨π u,ε u,sgn u,fun j => ?_⟩
  rw [sMatrix_swap r u j,sMatrix_swap r (π u) j]
  exact col _ _

theorem slight_orbit (s : IsSlightlyDegenerate ℂ C) (hr : PositiveRibbon r) :
    CommutingOrbit (root (intrinsic C)) := by
  obtain ⟨B⟩ := Fermionic.exists_sector s hr
  refine orbit_of_vacuum (r := r) fun σ => ?_
  obtain ⟨j,h⟩ := B.signed_row σ ((positive C).sq.trans (dim_eq r)) u
  exact ⟨j.val,h⟩

theorem root_integral (pu : IsPseudoUnitary C) : IsIntegral ℤ (root (intrinsic C)) := by
  apply IsIntegral.of_pow (by decide : 0 < (2:ℕ))
  rw [(positive C).sq,intrinsic_of_pu pu]
  exact (globalFPDim_integral C).map Complex.ofRealHom.toIntAlgHom

theorem root_totallyReal (C : Type*) [Category* C] [BraidedFusionCategory ℂ C]
    (σ : ℂ ≃+* ℂ) : ∃ a : ℝ, σ (root (intrinsic C)) = (a : ℂ) := by
  rw [(positive C).action]
  exact ⟨(sign σ (intrinsic C) : ℤ) * Real.sqrt (σ (intrinsic C)).re,by simp [root]⟩

theorem orbit_of_small_center (pu : IsPseudoUnitary C)
    (h : IsMugerNondegenerate C ∨ IsSlightlyDegenerate ℂ C) :
    CommutingOrbit (root (intrinsic C)) := by
  obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  exact h.elim (fun nd => nd_orbit (r.isModular_iff_isMugerNondegenerate.mpr nd))
    (fun s => slight_orbit s hr)

theorem cyclotomic_of_small_center (pu : IsPseudoUnitary C)
    (h : IsMugerNondegenerate C ∨ IsSlightlyDegenerate ℂ C) :
    IsCyclotomicInteger (root (intrinsic C)) :=
  (orbit_of_small_center pu h).cyclotomic (root_integral pu)

end CatLib.Signature
