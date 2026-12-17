/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:09:17 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootSlope

/-! # The lower bound on the order of every pivotal slope

A pivot on `P_N` acts on the lifts of the unit by a character. If the
base has no pivot, this character sends the sign to `-1`, since otherwise
restriction to the normalized lifts descends to the base. For `N = 2^r`,
the square of its value on an `N`-th root of the sign has order `2^r`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N : ℕ} [NeZero N]
local notation "μ" => rootsOfUnity (2 * N) ℂ
local notation "U" => 𝟙_ C

local notation "j" => BalancedCover.comparison (C := C)

omit [Fintype (SimpleClass C)] in
theorem scale_left {X : C} (x : X ≅ (doubleDual C).obj X) (a b : ℂ) :
    (λ_ X).hom ≫ ((a * b) • x.hom) =
      (((a • (doubleDualUnit (C := C)).hom) ⊗ₘ (b • x.hom)) ≫ (doubleDualTensor (𝟙_ C) X).hom) ≫
        (doubleDual C).map (λ_ X).hom := by
  rw [Linear.comp_smul, Pairings.lift_left_unitor x]
  simp only [Iso.trans_hom, tensorIso_hom, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

theorem unit_lift (z : μ) : (uniform z U).lift.hom = z.val.val • (doubleDualUnit (C := C)).hom := by
  rw [uniform_component, BalancedCover.comparison_unit]

/-- Phases multiply on the lifts of the unit. -/
def unitTensor (z w : μ) : uniform z U ⊗ uniform w U ≅ uniform (z * w) U :=
  isoMk (λ_ U) (by
    change (λ_ U).hom ≫ (uniform (z * w) U).lift.hom =
      (((uniform z U).lift.hom ⊗ₘ (uniform w U).lift.hom) ≫ _) ≫ _
    rw [unit_lift, unit_lift, unit_lift]
    exact scale_left (doubleDualUnit (C := C)) z.val.val w.val.val)

variable (p : PivotalStructure (Cover C N))

private theorem component_pow (z : μ) (c : ℂ) (h : (component p (uniform z U)).hom = c • (doubleDualUnit (C := C)).hom)
    (n : ℕ) : (component p (uniform (z ^ n) U)).hom = c ^ n • (doubleDualUnit (C := C)).hom := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_smul]
    have e : (uniform (1 : μ) U).lift.hom = (doubleDualUnit (C := C)).hom := by rw [unit_lift]; exact one_smul ℂ _
    have nat := component_natural p (A := 𝟙_ (Cover C N)) (B := uniform (1 : μ) U) (𝟙 U)
      (by erw [e, (doubleDual C).map_id U, Category.id_comp, Category.comp_id]; rfl)
    erw [Category.id_comp, (doubleDual C).map_id U, Category.comp_id] at nat
    exact nat.trans (congrArg Subtype.val (pivotal_unit_component p))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have nat := component_natural p (A := uniform (z ^ n) U ⊗ uniform z U)
      (B := uniform (z ^ n * z) U) (λ_ U).hom (unitTensor (C := C) (z ^ n) z).hom.2
    rw [component_tensor, ih, h] at nat
    apply (cancel_epi (λ_ U).hom).mp
    exact nat.trans (scale_left (doubleDualUnit (C := C)) (c ^ n) c).symm

private theorem sign_component (z : μ) (hz : z.val.val ^ N = -1) (c : ℂ)
    (h : (component p (uniform z U)).hom = c • (doubleDualUnit (C := C)).hom) :
    (BalancedCover.component (restrict p) (signObject C)).hom = c ^ N • (doubleDualUnit (C := C)).hom := by
  have he : (uniform (z ^ N) U).lift.hom = (signObject C).lift.1.hom := by
    rw [unit_lift]
    change (z.val ^ N).val • (doubleDualUnit (C := C)).hom = (-1 : ℂ) • (BalancedCover.lift C U).1.hom
    rw [Units.val_pow_eq_pow_val, hz, BalancedCover.lift_unit]
  have nat := component_natural p (A := uniform (z ^ N) U) (B := normalized N (signObject C))
    (𝟙 U) (by erw [Category.id_comp, (doubleDual C).map_id U, Category.comp_id]; exact he.symm)
  erw [Category.id_comp, (doubleDual C).map_id U, Category.comp_id] at nat
  exact nat.trans (component_pow p z c h N)

private theorem unit_scalar (z : μ) :
    ∃ c : ℂ, c ≠ 0 ∧ (component p (uniform z U)).hom = c • (doubleDualUnit (C := C)).hom := by
  let : Simple U := FusionCategory.simpleUnit ℂ
  let v : U ≅ (doubleDual C).obj U := component p (uniform z U)
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ (v.hom ≫ (doubleDualUnit (C := C)).inv)
  have hv : v.hom = c • (doubleDualUnit (C := C)).hom := by simpa [Linear.smul_comp] using (hc =≫ (doubleDualUnit (C := C)).hom).symm
  refine ⟨c, ?_, hv⟩
  intro hc
  exact id_nonzero U (by rw [← v.hom_inv_id, hv, hc, zero_smul, Limits.zero_comp])

/-- A bound on the slope order bounds the scalar of a pivot on a root
of the sign. The sign component is the `N`-th power of this scalar. -/
theorem sign_component_of_slope (m : ℕ) (hm : ∀ i, pivotalSlope ℂ p i ^ m = 1) :
    ∃ c : ℂ, c ^ (2 * m) = 1 ∧ c ^ (2 * N) = 1 ∧
      (BalancedCover.component (restrict p) (signObject C)).hom =
        c ^ N • (doubleDualUnit (C := C)).hom := by
  let : Simple U := FusionCategory.simpleUnit ℂ
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (NeZero.pos N)
  have ha' : a ^ (2 * N) = 1 := by rw [mul_comm, pow_mul, ha]; norm_num
  let z : μ := rootsOfUnity.mkOfPowEq a ha'
  obtain ⟨c,hn,h⟩ := unit_scalar p z
  have hp := ratio_pow p m hm (uniform z U)
  have : Simple (uniform z U).obj := inferInstanceAs (Simple U)
  have h' : (component p (uniform z U)).hom = c • (j).hom.app (uniform z U).obj :=
    h.trans (congrArg (c • ·) BalancedCover.comparison_unit.symm)
  rw [ratio_of_component _ _ _ hn h', inv_pow, inv_eq_one, ← pow_mul] at hp
  have hs : c ^ (2 * N) = 1 := by
    have u : z ^ (2 * N) = z ^ 0 := by
      rw [pow_zero]
      exact Subtype.ext ((mem_rootsOfUnity ..).mp z.property)
    have e := component_pow p z c h (2 * N)
    rw [u, component_pow p z c h 0, pow_zero] at e
    have nz : (doubleDualUnit (C := C)).hom ≠ 0 := fun hz =>
      id_nonzero U (by rw [← doubleDualUnit.hom_inv_id, hz, Limits.zero_comp])
    exact smul_left_injective ℂ nz e.symm
  exact ⟨c, hp, hs, sign_component p z ha c h⟩

/-- If the scalar at the chosen root is an `N`-th root of unity, restriction
of the pivot descends through the sphericalization. -/
theorem descend_or_dvd {r : ℕ} (hN : N = 2 ^ r) (m : ℕ)
    (hm : ∀ i, pivotalSlope ℂ p i ^ m = 1) :
    (BalancedCover.component (restrict p) (signObject C)).hom = (doubleDualUnit (C := C)).hom ∨ 2 ^ r ∣ m := by
  obtain ⟨c,hp,hs,sc⟩ := sign_component_of_slope p m hm
  by_cases he : c ^ N = 1
  · exact Or.inl (sc.trans (by rw [he, one_smul]))
  right
  have div := orderOf_dvd_of_pow_eq_one hs
  rw [hN, ← pow_succ'] at div
  obtain ⟨k,hk,ek⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  have hkr : ¬ k ≤ r := by
    intro le
    apply he
    rw [← orderOf_dvd_iff_pow_eq_one, hN, ek]
    exact pow_dvd_pow 2 le
  have hm' := orderOf_dvd_of_pow_eq_one hp
  rw [ek, show k = r + 1 by omega, pow_succ'] at hm'
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hm'

/-- Every slope order is divisible by the height bound for nonpivotal input. -/
theorem lower_bound {r : ℕ} (h : ¬ Nonempty (PivotalStructure C))
    (q : PivotalStructure (Cover C (2 ^ r))) (m : ℕ) (hm : ∀ i, pivotalSlope ℂ q i ^ m = 1) :
    2 ^ r ∣ m := by
  rcases descend_or_dvd q (r := r) rfl m hm with e | e
  · exact (h ⟨BalancedCover.descend (restrict q) e⟩).elim
  · exact e

end CatLib.RootCover
