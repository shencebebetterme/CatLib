/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:08:15 +08:00
-/
module

public import CatLib.Modular.Transitive.Lift
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Determinants of cyclic bases on invariant subspaces -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Matrix Module
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem cyclic_det (F : End ℂ W) {l : ℕ} (pos : 0 < l) (v : W)
    (li : LinearIndependent ℂ (fun i : Fin l => (F^i.val) v))
    (bound : finrank ℂ W ≤ l) {a : ℂ} (last : (F^l) v = a • v) :
    a = (Equiv.Perm.sign (finRotate l) : ℂ) * LinearMap.det F := by
  cases l with
  | zero => omega
  | succ n =>
    have dim := li.fintype_card_le_finrank
    rw [Fintype.card_fin] at dim
    let b := basisOfLinearIndependentOfCardEqFinrank' _ li
      ((Fintype.card_fin _).trans (le_antisymm dim bound))
    let w (i : Fin (n+1)) := if i = Fin.last n then a else (1:ℂ)
    have step (j : Fin (n+1)) : F (b j) = w j • b (finRotate _ j) := by
      simp only [b,coe_basisOfLinearIndependentOfCardEqFinrank',w]
      by_cases e : j = Fin.last n
      · rw [e,finRotate_last,ite_eq_left rfl,Fin.val_last,Fin.val_zero,pow_zero,
          End.one_apply,← End.mul_apply,← pow_succ',last]
      · rw [coe_finRotate_of_ne_last e,ite_eq_right e,one_smul,pow_succ',End.mul_apply]
    let M := LinearMap.toMatrix b b F
    have e : M.submatrix (finRotate _) id = diagonal w := by
      ext i j
      simp only [M,submatrix_apply,id_eq,LinearMap.toMatrix_apply,step,map_smul,
        Basis.repr_self,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply,
        EmbeddingLike.apply_eq_iff_eq,diagonal_apply]
      by_cases h : i = j
      · subst j; simp
      · simp [h,Ne.symm h]
    have eq := Matrix.det_permute (finRotate (n+1)) M
    rw [e,det_diagonal,show ∏ i, w i = a by simp [w]] at eq
    exact eq.trans (by rw [← LinearMap.det_toMatrix b F])

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I → ℂ
local notation "π" => ProjGenLinGroup.mk
local notation "sc" => GeneralLinearGroup.scalar I

def On (U : Submodule ℂ (V)) (D : GL I ℂ) (F : End ℂ U) : Prop :=
  ∀ x : U, (F x).val = act D x.val

namespace On
variable {U : Submodule ℂ (I → ℂ)} {D E : GL I ℂ} {F G : End ℂ U}

theorem mul (h : On U D F) (k : On U E G) : On U (D*E) (F*G) := by
  intro x
  rw [End.mul_apply,h,k,map_mul,End.mul_apply]

theorem pow (h : On U D F) (n : ℕ) : On U (D^n) (F^n) := by
  induction n with
  | zero => intro x;rw [pow_zero,pow_zero,map_one,End.one_apply,End.one_apply]
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem period (h : On U D F) {p : ℕ} (hp : D^p = 1) : LinearMap.det F ^ p = 1 := by
  have e : F^p = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [h.pow p x,hp,map_one,End.one_apply,End.one_apply]
  rw [← map_pow,e,map_one]

end On

end CatLib.TranslationSpectrum
