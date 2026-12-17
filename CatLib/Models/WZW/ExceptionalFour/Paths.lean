/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:12:32 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Channels
public import CatLib.FusionCategory.IsotypicBasis

/-! # The categorical path matrices for G₂ at level four

Each active path gives an inclusion and a projection. Zero entries at
the missing paths keep one common matrix size for all nine targets.
Composition of morphisms acts in row-vector order.
-/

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

def enter (a : Target) (i : Path) : X (target a) ⟶ V ⊗ X (nb i) :=
  if h : active a i then (channel h).i else 0

def leave (a : Target) (i : Path) : V ⊗ X (nb i) ⟶ X (target a) :=
  if h : active a i then (channel h).r else 0

def ι (a : Target) (i : Path) : X (target a) ⟶ W :=
  enter a i ≫ V ◁ (part i).i

def π (a : Target) (i : Path) : W ⟶ X (target a) :=
  V ◁ (part i).r ≫ leave a i

theorem single_sum (i : Path) : ∑ a, leave a i ≫ enter a i = 𝟙 (V ⊗ X (nb i)) := by
  apply simple_ext
  intro a f
  obtain ⟨j,rfl⟩ := target_bijective.surjective a
  by_cases h : active j i
  · rw [comp_sum,Finset.sum_eq_single j]
    · rw [enter,leave,dite_eq_left h,dite_eq_left h,← proj,through _ h,ite_eq_left rfl,comp_id]
    · intro k _ ne
      rw [← assoc, simple_zero (target_bijective.injective.ne ne.symm) (f ≫ leave k i),zero_comp]
    · simp
  · rw [path_zero h f,zero_comp,zero_comp]

theorem sum_return (i : Path) : ∑ a, π a i ≫ ι a i = p i := by
  simp only [π,ι,assoc,← comp_sum]
  simp only [← assoc (leave _ i),← sum_comp,single_sum,id_comp]
  rw [p,P,proj,whiskerLeft_comp]

theorem ι_p (a : Target) (i j : Path) : ι a i ≫ p j = if i = j then ι a i else 0 := by
  rw [ι,p,assoc,← whiskerLeft_comp]
  have h := through (part j) (adj_nb j) (part i).i
  simp only [nb_injective.eq_iff] at h
  unfold P
  rw [h]
  split <;> simp

theorem ι_π (a : Target) (i j : Path) :
    ι a i ≫ π a j = if i = j ∧ active a i then 𝟙 _ else 0 := by
  rw [ι,π,assoc,← whiskerLeft_comp_assoc]
  by_cases h : i = j
  · subst j
    rw [Retract.retract,whiskerLeft_id,id_comp]
    by_cases e : active a i <;> simp [enter,leave,e,Retract.retract]
  · rw [simple_zero (nb_injective.ne h) ((part i).i ≫ (part j).r)]
    simp [h]

def mat (a : Target) (f : W ⟶ W) : Matrix Path Path ℂ :=
  Matrix.of fun i j => simpleScalar ℂ _ (ι a i ≫ f ≫ π a j)

theorem mat_smul (a : Target) (f : W ⟶ W) (i j : Path) :
    mat a f i j • 𝟙 (X (target a)) = ι a i ≫ f ≫ π a j :=
  simpleScalar_smul_id ℂ _

theorem mat_supported (a : Target) (f : W ⟶ W) : supported a (mat a f) := by
  intro i j h
  apply smul_left_injective ℂ (id_nonzero (X (target a)))
  rcases h with h|h <;> simp [mat_smul,ι,enter,π,leave,h]

theorem mat_id (a : Target) (i j : Path) :
    mat a (𝟙 W) i j = if i = j ∧ active a i then 1 else 0 := by
  apply smul_left_injective ℂ (id_nonzero (X (target a)))
  dsimp only
  rw [mat_smul,id_comp,ι_π]
  split <;> simp

@[simp] theorem mat_zero (a : Target) : mat a 0 = 0 := by
  ext i j
  simp [mat]

theorem mat_scale (a : Target) (c : ℂ) (f : W ⟶ W) :
    mat a (c • f) = c • mat a f := by
  ext i j
  simp [mat,Linear.comp_smul,Linear.smul_comp]

theorem mat_add (a : Target) (f g : W ⟶ W) : mat a (f + g) = mat a f + mat a g := by
  ext i j
  simp [mat,comp_add,add_comp]

theorem mat_sub (a : Target) (f g : W ⟶ W) : mat a (f - g) = mat a f - mat a g := by
  ext i j
  simp [mat,comp_sub,sub_comp]

theorem path_expand (a : Target) (f : X (target a) ⟶ W) (i : Path) :
    f ≫ p i = f ≫ π a i ≫ ι a i := by
  rw [← sum_return,comp_sum,Finset.sum_eq_single a]
  · intro b _ ne
    rw [← assoc,simple_zero (target_bijective.injective.ne ne.symm) (f ≫ π b i),zero_comp]
  · simp

theorem path_action (a : Target) (f : W ⟶ W) (i j : Path) :
    ι a i ≫ f ≫ p j = mat a f i j • ι a j := by
  rw [← assoc,path_expand, ← assoc,assoc (ι a i) f (π a j),← mat_smul,Linear.smul_comp,id_comp]

theorem mat_comp (a : Target) (f g : W ⟶ W) : mat a (f ≫ g) = mat a f * mat a g := by
  ext i j
  apply smul_left_injective ℂ (id_nonzero (X (target a)))
  dsimp only
  rw [mat_smul,Matrix.mul_apply,Finset.sum_smul]
  simp only [mul_smul,mat_smul]
  have exp : ∑ k, mat a f i k • ι a k = ι a i ≫ f := by
    simp only [← path_action,← comp_sum,sum_p,comp_id]
  simpa only [sum_comp,Linear.smul_comp,assoc] using congrArg (· ≫ g ≫ π a j) exp.symm

theorem mat_ext {f g : W ⟶ W} (h : ∀ a, mat a f = mat a g) : f = g := by
  apply simple_ext
  intro a x
  obtain ⟨a,rfl⟩ := target_bijective.surjective a
  have e (i : Path) : ι a i ≫ f = ι a i ≫ g := by
    have e (j) : ι a i ≫ f ≫ p j = ι a i ≫ g ≫ p j := by rw [path_action,path_action,h]
    simpa only [← comp_sum,sum_p,comp_id] using Finset.sum_congr (s₁ := Finset.univ)
      rfl (fun j _ => e j)
  have u (i) : (x ≫ p i) ≫ f = (x ≫ p i) ≫ g := by
    rw [path_expand,assoc,assoc,assoc,assoc,e]
  simpa only [← sum_comp,← comp_sum,sum_p,comp_id] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => u i)

theorem mat_E0_zero (a : Target) (ha : a ≠ 6) : mat a E0 = 0 := by
  ext i j
  apply smul_left_injective ℂ (id_nonzero (X (target a)))
  dsimp only
  rw [mat_smul,← start_proj,assoc,← assoc,
    simple_zero (target_bijective.injective.ne ha) (ι a i ≫ start.r)]
  simp

end CatLib.WZW.ExceptionalFour
