/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:43:23 +08:00
-/
module

public import CatLib.Modular.Group.UnipotentKernel
public import CatLib.Modular.CongruenceDescent
public import CatLib.Modular.Group.Level
public import Mathlib.RingTheory.Coprime.Lemmas

/-! # Uniform separation by congruence representations of the modular group
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open Matrix SpecialLinearGroup ModularGroup CongruenceSubgroup
open scoped MatrixGroups

variable {H : Type*} [Group H] {N : ℕ} [NeZero N]
    (φ : SL(2,ℤ) →* H) {g : SL(2,ℤ)}

/-- A kernel element imposes a divisibility constraint on the order
of the image of the standard translation. -/
private theorem period_relation (h : Gamma N ≤ φ.ker) (hg : φ g = 1) (r : ℤ) :
    let u := (1 + r * g 1 0 ^ 2 : ℤ)
    ∃ n : ℕ, ((u : ZMod (orderOf (φ T))) ^ 2 - 1) * (u : ZMod (orderOf (φ T))) ^ n = 0 := by
  obtain ⟨f,hf⟩ := exists_congruence_descent φ h
  have ht := hf T
  rw [reduction_translation] at ht
  have hp (x : ZMod N) : f (upper x) = φ T ^ x.val := by
    rw [← ht, ← map_pow, upper_pow, one_mul, ZMod.natCast_zmod_val]
  let π := ZMod.castHom (orderOf_map_T_dvd_of_Gamma_le_ker φ h) (ZMod (orderOf (φ T)))
  have hu (x : ZMod N) (hx : f (upper x) = f (upper 1)) : π x = 1 := by
    have hz : φ T ^ x.val = φ T ^ 1 := by rw [← hp,hx,ht,pow_one]
    have he := (ZMod.natCast_eq_natCast_iff ..).mpr (pow_eq_pow_iff_modEq.mp hz)
    rw [← ZMod.natCast_zmod_val x,map_natCast, he,Nat.cast_one]
  obtain ⟨n,hn⟩ := upper_eq_of_kernel f ((hf g).trans hg) (r : ZMod N)
  have he := hu _ hn
  have hg' : (reduction N g) 1 0 = (g 1 0 : ZMod N) := by
    rw [SL_reduction_mod_hom_val]
  rw [hg'] at he
  simp only [map_add,map_mul,map_one,map_sub,map_pow,map_intCast,add_eq_left] at he
  refine ⟨n, ?_⟩
  push_cast
  exact he

/-- An explicit integer obstruction independent of the congruence quotient.
The two choices of shear have coprime pivots, so they work also at composite
levels and at powers of two. -/
theorem translation_order_dvd (h : Gamma N ≤ φ.ker) (hg : φ g = 1) :
    (orderOf (φ T) : ℤ) ∣ ((1 + g 1 0 ^ 2)^2 - 1) * ((1 + 2 * g 1 0 ^ 2)^2 - 1) := by
  obtain ⟨n,hn⟩ := period_relation φ h hg 1
  obtain ⟨m,hm⟩ := period_relation φ h hg 2
  let c : ZMod (orderOf (φ T)) := (g 1 0 : ℤ)
  let u := 1 + c ^ 2
  let v := 1 + 2*c ^ 2
  have hcop : IsCoprime u v := ⟨2,-1, by unfold u v; ring⟩
  obtain ⟨a,b,hab⟩ := hcop.pow (m := n) (n := m)
  rw [one_mul] at hn
  push_cast at hn hm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  change (u^2 - 1) * (v^2 - 1) = 0
  change (u^2 - 1) * u^n = 0 at hn
  change (v^2 - 1) * v^m = 0 at hm
  linear_combination a * (v^2 - 1) * hn + b * (u^2 - 1) * hm -
    (u^2 - 1) * (v^2 - 1) * hab

private theorem exists_conjugate_entry (hg : g ∉ Subgroup.center SL(2,ℤ)) :
    ∃ A : SL(2,ℤ), (A * g * A⁻¹) 1 0 ≠ 0 := by
  by_cases hc : g 1 0 = 0
  · by_cases hb : g 0 1 = 0
    · have hd := g.property
      rw [Matrix.det_fin_two, hc,mul_zero,sub_zero] at hd
      have he : g 0 0 = g 1 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with h|h <;> exact h.1.trans h.2.symm
      apply False.elim
      apply hg
      refine SpecialLinearGroup.mem_center_iff.mpr ⟨g 0 0, ?_, ?_⟩
      · simpa [sq,he] using hd
      rw [Matrix.scalar_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc,hb,he]
    refine ⟨S,?_⟩
    rw [S_inv, coe_mul, coe_mul, coe_S, coe_neg]
    simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,hb]
  exact ⟨1,by simpa using hc⟩

/-- Each noncentral element has a uniform detection threshold for *all*
congruence representations, independently of the target group. -/
theorem exists_translation_bound (hg : g ∉ Subgroup.center SL(2,ℤ)) :
    ∃ B : ℕ, ∀ {H : Type*} [Group H] (φ : SL(2,ℤ) →* H) {N : ℕ} [NeZero N],
      Gamma N ≤ φ.ker → B < orderOf (φ T) → φ g ≠ 1 := by
  obtain ⟨A,hA⟩ := exists_conjugate_entry hg
  let c := (A * g * A⁻¹) 1 0
  let d := ((1+c^2)^2 - 1)*((1+2*c^2)^2-1)
  have hpos : 0 < d := by
    rw [show d = c^2 * (2+c^2) * (4*c^2 * (1+c^2)) by unfold d; ring]
    have hc : c ≠ 0 := hA
    positivity
  refine ⟨d.natAbs, ?_⟩
  intro H _ φ N _ h ho he
  have hc : φ (A * g * A⁻¹) = 1 := by simp [he]
  have hd : (orderOf (φ T) : ℤ) ∣ d := translation_order_dvd φ h hc
  exact (not_le_of_gt ho) (Nat.le_of_dvd (Int.natAbs_pos.mpr hpos.ne')
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd))

end CatLib.CongruenceProjection
