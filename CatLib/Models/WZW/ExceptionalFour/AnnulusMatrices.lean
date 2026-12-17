/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:14:59 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Paths

/-! # Relations between the path matrices and the two spectral projectors -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000

open MonoidalLinear MonoidalPreadditive BraidedCategory Semisimple
open Category Preadditive

theorem mat_slice (a : Target) (f g : W ⟶ W) (k i j : Path) :
    mat a (f ≫ p k ≫ g) i j = mat a f i k * mat a g k j := by
  apply smul_left_injective ℂ (id_nonzero (X (target a)))
  dsimp only
  rw [mat_smul,mul_smul,mat_smul]
  simp only [assoc]
  rw [← assoc f (p k),← assoc (ι a i) (f ≫ p k),path_action,Linear.smul_comp]

private theorem mat_minor (a : Target) {Z : S} (r : Retract Z W)
    (t : X (target a) ⟶ Z) (ht : ∀ f : X (target a) ⟶ Z, ∃ c : ℂ, c • t = f) :
    minor (mat a (r.r ≫ r.i)) := by
  choose c hc using fun i => ht (ι a i ≫ r.r)
  have h (i j) : mat a (r.r ≫ r.i) i j =
      c i * simpleScalar ℂ _ (t ≫ r.i ≫ π a j) := by
    apply smul_left_injective ℂ (id_nonzero (X (target a)))
    dsimp only
    rw [mat_smul,mul_smul,simpleScalar_smul_id,assoc,← assoc,← hc,Linear.smul_comp]
  intro i j k l
  simp only [h]
  ring

theorem mat_E0_minor (a : Target) : minor (mat a E0) := by
  by_cases h : a = 6
  · subst a
    rw [← start_proj]
    apply mat_minor 6 start (𝟙 Y)
    exact fun f => ⟨_, simpleScalar_smul_id ℂ f⟩
  rw [mat_E0_zero a h]
  intro i j k l
  simp

theorem mat_E1_minor (a : Target) : minor (mat a E1) := by
  rw [← mid_proj]
  by_cases h : Adj rho (target a)
  · exact mat_minor a mid (channel h).i (span h (inc_ne (channel h)))
  apply mat_minor a mid 0
  intro f
  exact ⟨0, by rw [zero_smul,path_zero h f]⟩

theorem mat_E1_zero (a : Target) (ha : ∀ i, pathTarget i ≠ a) : mat a E1 = 0 := by
  have off : ¬ Adj rho (target a) := by
    intro h
    obtain ⟨i,hi⟩ := (adj_rho _).mp h
    exact ha i (target_bijective.injective hi)
  ext i j
  apply smul_left_injective ℂ (id_nonzero (X (target a)))
  dsimp only
  rw [mat_smul,← mid_proj,assoc,← assoc,path_zero off (ι a i ≫ mid.r)]
  simp

theorem E1_E0 : E1 ≫ E0 = 0 := by
  rw [E1,E0,attach_comp,proj,proj,assoc,← assoc middle.i,
    simple_zero (show vector ≠ empty by decide) (middle.i ≫ vacuum.r)]
  simp [attach]

theorem mat_symm (i j : Path)
    (w : D 6 * mat 6 E0 i i * D 1 = D (pathTarget i))
    (h : E0 ≫ p i ≫ E1 ≫ p j ≫ E0 = E0 ≫ p j ≫ E1 ≫ p i ≫ E0) :
    mat 6 E0 j i * mat 6 E1 i j = mat 6 E0 i j * mat 6 E1 j i := by
  have n : mat 6 E0 i i ≠ 0 := by
    intro z
    rw [z,mul_zero,zero_mul] at w
    exact (Complex.ofReal_ne_zero.mpr (dim_pos (target (pathTarget i))).ne') w.symm
  have m := congrArg (fun f => mat 6 f i i) h
  rw [mat_slice,mat_slice,mat_slice,mat_slice] at m
  apply mul_left_cancel₀ n
  linear_combination m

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

theorem Ap (i : Path) : A ≫ p i = (nb i).twist • p i := by
  have h := R.θ.hom.naturality (part i).r
  change (part i).r ≫ R.θ.hom.app (X (nb i)) = R.θ.hom.app (V ⊗ Y) ≫ (part i).r at h
  rw [A, p, P, proj, ← whiskerLeft_comp, ← assoc, ← h, θ]
  simp [Linear.comp_smul, Linear.smul_comp, whiskerLeft_smul]

theorem pA (i : Path) : p i ≫ A = (nb i).twist • p i := by
  rw [A, p, P, proj, ← whiskerLeft_comp, assoc, twist_naturality]
  simp [Linear.comp_smul, whiskerLeft_smul]

theorem twist_nonzero (a : Label) : a.twist ≠ 0 := by
  rw [twist_pow]
  exact pow_ne_zero _ (q_prim.ne_zero (by decide))

theorem mat_inverse (a : Target) (i j : Path) :
    mat a C.inv i j = b i * b j / u a * mat a C.hom i j := by
  have e := congrArg (fun t => (ι a i ≫ C.inv) ≫ t ≫ p j) full_twist
  have fi : ι a i ≫ A = (nb i).twist • ι a i := by
    calc
      _ = (ι a i ≫ p i) ≫ A := by rw [ι_p,ite_eq_left rfl]
      _ = _ := by rw [assoc, pA, Linear.comp_smul,ι_p,ite_eq_left rfl]
  change (ι a i ≫ C.inv) ≫ (C.hom ≫ A ≫ C.hom ≫ A) ≫ p j =
    (ι a i ≫ C.inv) ≫ (rho.twist • R.θ.hom.app W) ≫ p j at e
  simp only [assoc, Iso.inv_hom_id_assoc, Ap, Linear.comp_smul, Linear.smul_comp] at e
  rw [← assoc,fi,Linear.smul_comp,← assoc (ι a i) C.inv,← assoc (ι a i ≫ C.inv),
    twist_naturality,Linear.smul_comp] at e
  have f := congrArg (· ≫ π a j) e
  have hyp : p j ≫ π a j = π a j := by
    rw [p,P,proj,π,← whiskerLeft_comp_assoc,assoc,Retract.retract,comp_id]
  simp only [Linear.smul_comp,assoc,hyp,← mat_smul,smul_smul] at f
  have r := smul_left_injective ℂ (id_nonzero (X (target a))) f
  unfold b u
  have nr := twist_nonzero rho
  have na := twist_nonzero (target a)
  field_simp
  linear_combination -r

end CatLib.WZW.ExceptionalFour
