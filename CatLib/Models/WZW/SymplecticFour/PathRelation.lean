/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:45:36 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.ReturningPaths

/-! # Anticommutation on every simple summand of a two-step path
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour.Spin

open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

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

theorem step_diag {a : Label} (ha : a ≠ rho) {i j : I} (n : b i ≠ b j) (ua : u a = b i * b j)
    {f : X a ⟶ W} (hf : f ≫ p i = f) :
    step f i i = (diag i j * (diag i j - δ)) • f := by
  have h := block hf i
  rw [ua, hf, ← assoc f E, off ha, zero_comp, smul_zero, add_zero] at h
  have e : f ≫ C.hom ≫ p i = diag i j • f := by
    apply smul_right_injective _ (mul_ne_zero (b_ne i) (sub_ne_zero.mpr n.symm))
    dsimp only
    rw [mul_sub, h, smul_smul, ← mul_sub, diag, mul_assoc (b i) (b j - b i),
      mul_div_cancel₀ _ (sub_ne_zero.mpr n.symm)]
    module
  have t : f ≫ C.inv ≫ p i = (diag i j - δ) • f := by
    have l := congrArg (fun g ↦ f ≫ g ≫ p i) skein_W
    simp only [sub_comp, comp_sub, e, Linear.smul_comp, Linear.comp_smul,
      add_comp, id_comp, comp_add, hf] at l
    rw [← assoc f E, off ha,zero_comp,smul_zero,add_zero] at l
    rw [sub_smul]
    rw [sub_eq_iff_eq_add.mp l]
    abel
  rw [step, ← assoc, ← assoc (f ≫ C.hom), assoc f C.hom, e, Linear.smul_comp, t, smul_smul]

private theorem reduce_pair {i l : I} (ne : i ≠ l) {a : Label} (g : I → (X a ⟶ W))
    (h : ∀ k, k ≠ i → k ≠ l → g k = 0) : ∑ k, g k = g i + g l := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i,l} : Finset I)) (by
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton, not_or] at hk
    exact h k hk.1 hk.2)]
  simp [ne]

def factor (i j k : I) : Mat := spin i * spin k + spin k * spin j

theorem two_paths {a : Label} (ha : a ≠ rho) {i : I} (hi : Adj (nb i) a)
    {f : X a ⟶ W} (hf : f ≫ p i = f) (j : I) (r s : U) :
    ∑ k, factor i j k r s • step f k j = 0 := by
  obtain ⟨l,ne,ed,n,ua,all⟩ := paired a ha i hi
  by_cases hj : Adj (nb j) a
  · have van (k) (hki : k ≠ i) (hkl : k ≠ l) : step f k j = 0 :=
      step_vanish f k j (fun h ↦ (all k h).elim hki hkl)
    have su := step_sum f j
    rw [reduce_pair ne _ van] at su
    rw [reduce_pair ne _ (fun k e g ↦ by rw [van k e g,smul_zero])]
    rcases all j hj with hj'|hj'
    · subst j
      have di := step_diag ha n ua hf
      rw [hf, di] at su
      rw [di, eq_sub_of_add_eq' su]
      have eq := congrArg (fun m : Mat ↦ m r s) (spin_diag _ _ ed n)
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

theorem at_path (i j : I) (r s : U) : ∑ k, factor i j k r s • step (path i) k j = 0 := by
  have eq := congrArg (fun m : Mat ↦ m r s) (spin_cross i j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at eq
  simp only [step, path_double, smul_smul, ← Finset.sum_smul]
  rw [show (∑ k, factor i j k r s * (H j / H i * (cross i k * cross k j))) =
    H j / H i * (∑ k, (cross i k * cross k j) * factor i j k r s) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  rw [show (∑ k, (cross i k * cross k j) * factor i j k r s) = 0 from eq, mul_zero, zero_smul]

/-- The block anticommutator, for arbitrary input and output labels. -/
theorem path_relation {a : Label} (i j : I) (r s : U) (f : X a ⟶ W) (hf : f ≫ p i = f) :
    ∑ k, factor i j k r s • step f k j = 0 := by
  by_cases ha : a = rho
  · subst a
    obtain ⟨d,rfl⟩ := path_span i f hf
    have e := congrArg (fun g ↦ d • g) (at_path i j r s)
    rw [smul_zero, Finset.smul_sum] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro k _
    rw [step, Linear.smul_comp, smul_comm, step]
  by_cases hi : Adj (nb i) a
  · exact two_paths ha hi hf j r s
  rw [p_vanish f hi] at hf
  rw [← hf]
  simp [step]

end CatLib.WZW.SymplecticFour.Spin
