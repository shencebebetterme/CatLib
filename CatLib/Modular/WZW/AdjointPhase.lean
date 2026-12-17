/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:49:33 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointLabel
public import CatLib.Modular.WZW.HighestTwist

/-! # The adjoint twist on the outer alcove layer

The adjoint Casimir is twice the dual Coxeter number. Its monodromy
with a highest line of level k exactly cancels the adjoint twist,
although the twist itself is nontrivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open DynkinType
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}

theorem adjoint_vector (b : Weight t k) (hb : b.val = t.adjointLabel) :
    b.vector = t.adjointPoint := by
  apply t.dynkinCoordinates.injective
  rw [vector,Equiv.apply_symm_apply,hb]
  exact funext fun i => (t.adjointPoint_coord i).symm

theorem adjoint_pair (a b : Weight t k) (hb : b.val = t.adjointLabel) :
    t.levelForm.form a.vector b.vector = t.level a.val := by
  rw [adjoint_vector b hb]
  change t.levelForm.form a.vector ((t.rootPairing ℝ).coroot (t.base ℝ).highestRoot) = _
  rw [← t.levelForm.root_apply_of_length_two t.highestCoroot_norm,t.highestRoot_apply]
  simp [vector_pairing,level]

theorem adjoint_casimir (b : Weight t k) (hb : b.val = t.adjointLabel) :
    b.casimir = 2 * t.dualCoxeter := by
  rw [casimir_eq_sum,adjoint_vector b hb]
  have hv : t.adjointPoint.val = fun i => (t.comark i : ℝ) := t.coroot_highestRoot
  have he := congrArg (fun n : ℕ => (n : ℝ)) t.level_adjointLabel
  rw [hv,hb,dualCoxeter]
  simp only [level,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
    mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at he ⊢
  rw [he]
  ring

private def ζ (t : DynkinType) (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / t.shiftedLevel k)

private theorem primitive (t : DynkinType) (k : ℕ) : IsPrimitiveRoot (ζ t k) (t.shiftedLevel k) :=
  Complex.isPrimitiveRoot_exp _ (t.shiftedLevel_pos k).ne'

private theorem twist_adjoint (b : Weight t k) (hb : b.val = t.adjointLabel) :
    b.twist = ζ t k ^ t.dualCoxeter := by
  rw [twist,adjoint_casimir b hb,ζ,← Complex.exp_nat_mul,shiftedLevel]
  congr 1
  push_cast
  ring

theorem adjointPhase (a b : Weight t k) (ha : t.level a.val = k) (hb : b.val = t.adjointLabel) :
    (a.twist * b.twist) * (t.cartanPhase k a.integralLabel b.integralLabel *
      t.cartanPhase k b.integralLabel a.integralLabel) = a.twist := by
  have hm : t.cartanPhase k a.integralLabel b.integralLabel *
      t.cartanPhase k b.integralLabel a.integralLabel = ζ t k ^ k := by
    rw [t.cartanPhase_symm k b.integralLabel,cartanPhase,← Complex.exp_add,
      ζ,← Complex.exp_nat_mul]
    have h : t.levelForm.form (t.dynkinCoordinates.symm a.integralLabel)
        (t.dynkinCoordinates.symm b.integralLabel) = (k : ℝ) := by
      exact (adjoint_pair a b hb).trans (congrArg Nat.cast ha)
    rw [h]
    congr 1
    push_cast
    ring
  rw [hm,twist_adjoint b hb,mul_assoc,← pow_add,Nat.add_comm,
    show k + t.dualCoxeter = t.shiftedLevel k from rfl,(primitive t k).pow_eq_one,mul_one]

theorem adjoint_twist_ne_one (b : Weight t k) (hb : b.val = t.adjointLabel) : b.twist ≠ 1 := by
  have hl := b.property
  rw [hb,t.level_adjointLabel] at hl
  rw [twist_adjoint b hb]
  exact (primitive t k).pow_ne_one_of_pos_of_lt t.dualCoxeter_pos.ne' (by
    unfold shiftedLevel
    omega)

end CatLib.WZW.Weight
