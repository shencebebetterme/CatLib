/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:27:09 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Spectrum

/-! # The two paths from the Weyl vector through a prescribed neighbor -/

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

abbrev W := V ⊗ V ⊗ Y
abbrev C := BraidedOperator.cross V V Y
def p (i : I) := V ◁ P i

theorem sum_p : ∑ i, p i = 𝟙 W := by
  unfold p
  rw [← whiskerLeft_sum, P_sum, whiskerLeft_id]

@[reassoc] theorem p_mul (i j : I) : p i ≫ p j = if i = j then p i else 0 := by
  rw [p, p, ← whiskerLeft_comp, P_mul]
  split <;> simp

theorem p_vanish {a : Label} (f : X a ⟶ W) {i : I} (h : ¬Adj (nb i) a) : f ≫ p i = 0 := by
  rw [p, P, proj, whiskerLeft_comp, ← assoc, path_zero h (f ≫ V ◁ (part i).r), zero_comp]



theorem skein_W : C.hom - κ • C.inv = δ • 𝟙 W := by
  have h := congrArg (fun t ↦ (α_ V V Y).inv ≫ t ▷ Y ≫ (α_ V V Y).hom) skein
  have sub : (B.hom - κ • B.inv) ▷ Y = B.hom ▷ Y - (κ • B.inv) ▷ Y := (tensorRight Y).map_sub
  simpa only [assoc, sub, C, BraidedOperator.cross, B, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, smul_whiskerRight,
    id_whiskerRight, sub_comp, comp_sub, Linear.smul_comp, Linear.comp_smul,
    id_comp, Iso.inv_hom_id] using h

def power : I → ℕ := ![27,11,59,43]
def b (i : I) := q ^ power i
def u (a : Label) := a.twist / rho.twist
theorem b_ne (i : I) : b i ≠ 0 := pow_ne_zero _ q_ne

theorem nb_twist (i : I) : (nb i).twist = rho.twist * b i := by
  rw [twist_pow, twist_pow, b, ← pow_add, qmod, qmod (exponent rho + _)]
  exact congrArg (q ^ ·) ((show ∀ j, exponent (nb j) % 64 =
    (exponent rho + power j) % 64 by decide +kernel) i)

theorem paired (a : Label) (i : I) (h : Adj (nb i) a) :
    ∃ l, i ≠ l ∧ b i ≠ b l ∧ u a = κ * (b i * b l) ∧
      ∀ j, Adj (nb j) a → j = i ∨ j = l := by
  obtain ⟨l,n,ne,eq,all⟩ := (show ∀ a i, Adj (nb i) a →
      ∃ l, i ≠ l ∧ power i ≠ power l ∧ (exponent a + 2) % 64 =
       (power i + power l + exponent rho) % 64 ∧ ∀ j, Adj (nb j) a → j = i ∨ j = l
       by decide +kernel) a i h
  have lt := (show ∀ i, power i < 64 by decide +kernel)
  refine ⟨l,n,fun e => ne (q_prim.injOn_pow (Finset.mem_range.mpr (lt i)) (Finset.mem_range.mpr (lt l)) e),?_,all⟩
  rw [u, div_eq_iff (twist_ne _), κ, mul_assoc, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ q_ne),
    twist_pow,twist_pow,b,b,mul_comm (q^2),← pow_add,← pow_add,← pow_add,
    qmod,qmod (power i + _ + _),eq]

def A := V ◁ R.θ.hom.app (V ⊗ Y)

private theorem monodromy :
    (doubleBraiding V (V ⊗ Y)).hom = C.hom ≫ V ◁ (doubleBraiding V Y).hom ≫ C.hom := by
  simp only [doubleBraiding, Iso.trans_hom, C, BraidedOperator.cross, Iso.symm_hom,
    whiskerRightIso_hom, braiding_tensor_left_hom, braiding_tensor_right_hom, whiskerLeft_comp]
  monoidal

theorem full_twist : C.hom ≫ A ≫ C.hom ≫ A = rho.twist • R.θ.hom.app W := by
  have inner : A = (vector.twist * rho.twist) • V ◁ (doubleBraiding V Y).hom := by
    rw [A, R.tensor, θ vector, θ rho]
    simp [MonoidalCategory.tensorHom_def, smul_whiskerRight, whiskerLeft_smul,
      Linear.comp_smul, smul_smul, mul_comm]
  have outer : R.θ.hom.app W =
      vector.twist • (C.hom ≫ V ◁ (doubleBraiding V Y).hom ≫ C.hom ≫ A) := by
    rw [R.tensor, θ vector, monodromy]
    simp [A, MonoidalCategory.tensorHom_def, smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rw [outer]
  rw [inner]
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul]
  module

theorem Ap (i : I) : A ≫ p i = (nb i).twist • p i := by
  have h := R.θ.hom.naturality (part i).r
  change (part i).r ≫ R.θ.hom.app (X (nb i)) = R.θ.hom.app (V ⊗ Y) ≫ (part i).r at h
  rw [A, p, P, proj, ← whiskerLeft_comp, ← assoc, ← h, θ]
  simp [Linear.comp_smul, Linear.smul_comp, whiskerLeft_smul]

theorem pA (i : I) : p i ≫ A = (nb i).twist • p i := by
  rw [A, p, P, proj, ← whiskerLeft_comp, assoc, twist_naturality]
  simp [Linear.comp_smul, whiskerLeft_smul]

theorem inverse_block {a : Label} {i : I} {f : X a ⟶ W} (hi : f ≫ p i = f) (j : I) :
    u a • (f ≫ C.inv ≫ p j) = (b i * b j) • (f ≫ C.hom ≫ p j) := by
  have e := congrArg (fun t ↦ (f ≫ C.inv) ≫ t ≫ p j) full_twist
  have fi : f ≫ A = (nb i).twist • f := by
    calc
      _ = (f ≫ p i) ≫ A := by rw [hi]
      _ = _ := by rw [assoc, pA, Linear.comp_smul, hi]
  change (f ≫ C.inv) ≫ (C.hom ≫ A ≫ C.hom ≫ A) ≫ p j =
    (f ≫ C.inv) ≫ (rho.twist • R.θ.hom.app W) ≫ p j at e
  simp only [assoc, Iso.inv_hom_id_assoc, Ap, Linear.comp_smul, Linear.smul_comp] at e
  rw [← assoc, fi, Linear.smul_comp, ← assoc f C.inv, ← assoc (f ≫ C.inv), twist_naturality,
    Linear.smul_comp] at e
  simp only [nb_twist, smul_smul, assoc] at e
  apply smul_right_injective _ (pow_ne_zero 2 (twist_ne rho))
  dsimp only
  unfold u
  rw [smul_smul, smul_smul, show rho.twist^2 * (a.twist / rho.twist) =
    rho.twist * a.twist by have := twist_ne rho; field_simp]
  convert e.symm using 2
  ring


theorem block {a : Label} {i : I} {f : X a ⟶ W} (hi : f ≫ p i = f) (j : I) :
    (u a - κ * (b i * b j)) • (f ≫ C.hom ≫ p j) = (u a * δ) • (f ≫ p j) := by
  have k : κ • (f ≫ C.inv ≫ p j) = f ≫ (κ • C.inv) ≫ p j := by
    rw [Linear.smul_comp,Linear.comp_smul]
  rw [sub_smul, mul_smul κ, ← inverse_block hi, smul_comm κ, ← smul_sub,
    k, ← comp_sub, ← sub_comp, skein_W,
    Linear.smul_comp, Linear.comp_smul, id_comp, smul_smul]

end CatLib.WZW.SpecialLinearFour.Spin
