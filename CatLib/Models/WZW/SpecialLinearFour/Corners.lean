/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:33:57 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.SimpleCurrent
public import CatLib.FusionCategory.ModularHeight.PowerBound

/-! # All simple currents in W(sl₄,4) -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
open ModularHeight TensorIdentityAut

def corner : Fin 4 → Label
  | 0 => empty
  | 1 => current
  | 2 => boson
  | 3 => ⟨![0,0,4],by decide⟩

theorem current_iff (a : Label) : IsTensorInvertible (labels a).rep ↔ ∃ i, a = corner i := by
  constructor
  · intro h
    have d : dim a = 1 := fusionFPDim_rep_of_invertible ℂ _ h
    rw [dim_eq] at d
    by_contra! ne
    have y₀ := y_pos
    have v₀ : 1 < v := by nlinarith [v_pos,v_sq]
    have g : 2 ≤ (coeff a).1 ∨ 1 ≤ (coeff a).2.2.1 :=
      (show ∀ a, (∀ i, a ≠ corner i) → 2 ≤ (coeff a).1 ∨ 1 ≤ (coeff a).2.2.1
        by decide +kernel) a ne
    unfold val at d
    have e : 0 ≤ ((coeff a).2.2.2 : ℝ)*y*v := by positivity
    have f : 0 ≤ ((coeff a).2.1 : ℝ)*y := by positivity
    rcases g with g | g
    · have l : (2:ℝ) ≤ (coeff a).1 := by exact_mod_cast g
      have m : 0 ≤ ((coeff a).2.2.1 : ℝ)*v := by positivity
      linarith
    have l : (1:ℝ) ≤ (coeff a).2.2.1 := by exact_mod_cast g
    nlinarith [Nat.cast_nonneg (α := ℝ) (coeff a).1]
  rintro ⟨i,rfl⟩
  apply tensorInvertible_of_fusionFPDim_sq ℂ
  change dim (corner i) ^ 2 = _
  rw [dim_eq,(show ∀ i, coeff (corner i) = (1,0,0,0) by decide +kernel) i]
  simp [val]

def powerClass (i : Fin 4) : (Skeleton S)ˣ :=
  ((isTensorInvertible_iff_isUnit _).mp ((current_iff _).mpr ⟨i,rfl⟩)).unit

theorem val_powerClass (i : Fin 4) : (powerClass i).val = toSkeleton (labels (corner i)).rep := rfl

theorem row_corner (i : Fin 4) : row ℂ (powerClass i) = labels (corner i) := by
  have e := (row_degree (powerClass i)).trans (val_powerClass i)
  simpa using SimpleClass.of_eq_iff.mpr (toSkeleton_eq_toSkeleton_iff.mp e)

theorem powerClass_bijective : Function.Bijective powerClass := by
  constructor
  · intro i j h
    have eq := labels.injective ((row_corner i).symm.trans ((congrArg (row ℂ) h).trans (row_corner j)))
    exact (show ∀ i j, corner i = corner j → i = j by decide +kernel) i j eq
  · intro g
    obtain ⟨a,ha⟩ := labels.surjective (row ℂ g)
    have e := (congrArg (fun i => toSkeleton (SimpleClass.rep i)) ha).trans (row_degree g)
    have hi : IsTensorInvertible (labels a).rep :=
      (isTensorInvertible_iff_isUnit _).mpr (e.symm ▸ g.isUnit)
    obtain ⟨i,rfl⟩ := (current_iff a).mp hi
    exact ⟨i,Units.ext e⟩

theorem powerClass_zero : powerClass 0 = 1 :=
  Units.ext (toSkeleton_eq_toSkeleton_iff.mpr unitIso)

theorem powerClass_succ (i : Fin 4) : powerClass (1+i) = powerClass 1 * powerClass i := by
  apply Units.ext
  change toSkeleton (labels (corner (1+i))).rep =
    toSkeleton K.rep * toSkeleton (labels (corner i)).rep
  rw [← Skeleton.toSkeleton_tensorObj, (show ∀ i, corner (1+i) = rotate (corner i) by decide +kernel) i]
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(K_tensor _).some.symm⟩

theorem powerClass_add (i j : Fin 4) : powerClass (i+j) = powerClass i * powerClass j := by
  have zero : powerClass (0+j) = powerClass 0 * powerClass j := by
    rw [zero_add,powerClass_zero,one_mul]
  have step (k : Fin 4) (h : powerClass (k+j) = powerClass k * powerClass j) :
      powerClass ((1+k)+j) = powerClass (1+k) * powerClass j := by
    rw [add_assoc,powerClass_succ,h,powerClass_succ k,mul_assoc]
  fin_cases i
  · exact zero
  · exact powerClass_succ j
  · exact step 1 (powerClass_succ j)
  · exact step 2 (step 1 (powerClass_succ j))

end CatLib.WZW.SpecialLinearFour
