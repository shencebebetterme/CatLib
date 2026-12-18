/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:55:19 +08:00
-/
module

public import CatLib.Modular.Transitive.Curve
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Small spectra force exact commutation of lifts -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Matrix Module
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I → ℂ
local notation "π" => ProjGenLinGroup.mk
local notation "sc" => GeneralLinearGroup.scalar I

def act : GL I ℂ →* End ℂ (V) where
  toFun A := A.val.mulVecLin
  map_one' := Matrix.mulVecLin_one
  map_mul' _ _ := Matrix.mulVecLin_mul _ _

theorem faithful (A : GL I ℂ) : Function.Injective (act A) := by
  intro x y eq
  have h := congrArg (act A⁻¹) eq
  rwa [← End.mul_apply,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,
    End.one_apply,End.one_apply] at h

theorem scalar_action (a : ℂˣ) (v : V) : act (sc a) v = (a:ℂ) • v := by
  change (sc a).val *ᵥ v = _
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply]
  exact funext (Matrix.mulVec_diagonal _ _)

theorem lifts {X Y : GL I ℂ} (h : π X = π Y) : ∃ a : ℂˣ, X = sc a * Y := by
  have eq : π (X*Y⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
  rw [ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar] at eq
  obtain ⟨a,e⟩ := eq
  exact ⟨a,mul_inv_eq_iff_eq_mul.mp e.symm⟩

def Short (p : ℕ) (s : Finset ℂ) (B : GL I ℂ) : Prop :=
  ∀ (z : ℂ) (v : V), v ≠ 0 → act B v = z • v → z ∈ s ∧ z^p = 1

variable {p : ℕ} {s : Finset ℂ} {B : GL I ℂ}

theorem Short.diag {f : I → ℂ} (h : B.val = diagonal f)
    (vals : ∀ i, f i ∈ s ∧ f i ^ p = 1) : Short p s B := by
  intro z v nv eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  have e : f i * v i = z * v i := by
    change B.val *ᵥ v = _ at eq
    rw [h] at eq
    exact (Matrix.mulVec_diagonal _ _ _).symm.trans (congrFun eq i)
  rw [← mul_right_cancel₀ hi e]
  exact vals i

theorem Short.conj (e : Short p s B) (S : GL I ℂ) : Short p s (S*B*S⁻¹) := by
  intro z v nv eq
  apply e z (act S⁻¹ v) (fun g => nv (faithful _ (g.trans (map_zero _).symm)))
  rw [← map_smul,← eq,← End.mul_apply,← End.mul_apply,← map_mul,← map_mul]
  simp [mul_assoc]

theorem Short.commute [Nonempty I] (e : Short p s B) (hp : p.Prime)
    (small : 2*s.card < p) (X : GL I ℂ) (h : Commute (π B) (π X)) : Commute B X := by
  obtain ⟨a,eq⟩ := lifts (show π (B*X) = π (X*B) by rw [map_mul,map_mul,h.eq])
  have one : (a:ℂ) = 1 := by
    apply linear hp s small (act B) (act X) (faithful _) _ _ e
    intro v
    rw [← End.mul_apply,← map_mul,eq,map_mul,End.mul_apply,scalar_action,map_mul,End.mul_apply]
  rw [show a = 1 from Units.ext one,map_one,one_mul] at eq
  exact eq

end CatLib.TranslationSpectrum
