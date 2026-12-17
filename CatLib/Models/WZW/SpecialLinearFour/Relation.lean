/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:29:58 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Spin

/-! # The anticommutation relation on two-step paths -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour.Spin
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

open MonoidalLinear MonoidalPreadditive BraidedCategory
open Category Preadditive

/-- One matrix entry of the conjugate of the intermediate projection. -/
def step {a : Label} (f : X a ⟶ W) (k j : I) := f ≫ C.hom ≫ p k ≫ C.inv ≫ p j

theorem step_sum {a : Label} (f : X a ⟶ W) (j : I) : ∑ k, step f k j = f ≫ p j := by
  simp only [step, ← comp_sum, ← sum_comp, sum_p, id_comp, Iso.hom_inv_id_assoc]

theorem step_vanish {a : Label} (f : X a ⟶ W) (k j : I) (h : ¬Adj (nb k) a) :
    step f k j = 0 := by
  rw [step, ← assoc, ← assoc (f ≫ C.hom), p_vanish _ h, zero_comp]

theorem step_last {a : Label} (f : X a ⟶ W) (k j : I) (h : ¬Adj (nb j) a) :
    step f k j = 0 := by
  simp only [step, ← assoc]
  exact p_vanish _ h

theorem step_diag {a : Label} {i j : I} (n : b i ≠ b j)
    (ua : u a = κ * (b i * b j)) {f : X a ⟶ W} (hf : f ≫ p i = f) :
    step f i i = t i j • f := by
  have h := block hf i
  rw [ua,hf,← mul_sub,← mul_sub] at h
  have e : f ≫ C.hom ≫ p i = diag i j • f := by
    have nz := sub_ne_zero.mpr n.symm
    apply smul_right_injective _ (mul_ne_zero κ_ne (mul_ne_zero (b_ne i) nz))
    dsimp only
    rw [h,smul_smul,diag]
    congr 1
    field_simp
  have d : f ≫ C.inv ≫ p i = ((diag i j - δ) / κ) • f := by
    have l := congrArg (fun g ↦ f ≫ g ≫ p i) skein_W
    simp only [sub_comp, comp_sub, e, Linear.smul_comp, Linear.comp_smul,
      id_comp, hf] at l
    apply smul_right_injective _ κ_ne
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ κ_ne, sub_smul]
    rw [sub_eq_iff_eq_add.mp l]
    abel
  rw [step, ← assoc, ← assoc (f ≫ C.hom), assoc f C.hom, e, Linear.smul_comp, d, smul_smul,t]

private theorem reduce_pair {i l : I} (ne : i ≠ l) {a : Label} (g : I → (X a ⟶ W))
    (h : ∀ k, k ≠ i → k ≠ l → g k = 0) : ∑ k, g k = g i + g l := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i,l} : Finset I)) (by
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton, not_or] at hk
    exact h k hk.1 hk.2)]
  simp [ne]

def factor (i j k : I) : Mat := spin i * spin k + spin k * spin j

theorem two_paths {a : Label} {i : I} (hi : Adj (nb i) a)
    {f : X a ⟶ W} (hf : f ≫ p i = f) (j : I) (r s : U) :
    ∑ k, factor i j k r s • step f k j = 0 := by
  obtain ⟨l,ne,n,ua,all⟩ := paired a i hi
  by_cases hj : Adj (nb j) a
  · have van (k) (hki : k ≠ i) (hkl : k ≠ l) : step f k j = 0 :=
      step_vanish f k j (fun h ↦ (all k h).elim hki hkl)
    have su := step_sum f j
    rw [reduce_pair ne _ van] at su
    rw [reduce_pair ne _ (fun k e g ↦ by rw [van k e g,smul_zero])]
    rcases all j hj with hj'|hj'
    · subst j
      have di := step_diag n ua hf
      rw [hf, di] at su
      rw [di, eq_sub_of_add_eq' su]
      have eq := congrArg (fun m : Mat ↦ m r s) (spin_diag _ _ n)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at eq
      have ez := congrArg (fun z : ℂ ↦ z • f) eq
      rw [zero_smul] at ez
      unfold factor
      simp only [Matrix.add_apply]
      linear_combination (norm := module) ez
    · subst l
      have fj : f ≫ p j = 0 := by
        rw [← hf, assoc, p_mul, ite_eq_right ne, comp_zero]
      rw [fj] at su
      have eq : factor i j i = factor i j j := by simp only [factor, spin_sq, add_comm]
      rw [eq, ← smul_add, su, smul_zero]
  · exact Finset.sum_eq_zero fun k _ ↦ by rw [step_last f k j hj, smul_zero]


/-- The block anticommutator, for arbitrary input and output labels. -/
theorem path_relation {a : Label} (i j : I) (r s : U) (f : X a ⟶ W) (hf : f ≫ p i = f) :
    ∑ k, factor i j k r s • step f k j = 0 := by
  by_cases hi : Adj (nb i) a
  · exact two_paths hi hf j r s
  rw [p_vanish f hi] at hf
  rw [← hf]
  simp [step]

end CatLib.WZW.SpecialLinearFour.Spin
