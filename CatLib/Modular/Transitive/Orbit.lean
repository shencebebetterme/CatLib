/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:07:30 +08:00
-/
module

public import CatLib.Modular.Transitive.Blocks

/-! # A local Cartan orbit consists of independent translation eigenvectors -/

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

variable {N : ℕ}

variable {ρ : SL(2,ZMod N) →* PGL(I,ℂ)} {S T : GL I ℂ} {f : I → ℂ}

namespace System
variable [NeZero N] (h : System ρ S T f)
include h

theorem rotate {v : (ZMod N)ˣ} {D : GL I ℂ} (hd : ρ (torus _ v) = π D) :
    ∃ (b : ℂ) (n : ℕ), ∀ (x : V) (z : ℂ), act T x = z • x →
      act T (act D x) = (b * z^n) • act D x := by
  let n := ((↑v⁻¹:ZMod N)^2).val
  have e := CubicMultiplier.diagonal_conj v⁻¹ n (ZMod.natCast_zmod_val _)
  change MulAut.conj (torus _ v⁻¹) (CongruenceProjection.upper 1) = _ at e
  rw [map_inv,MulAut.conj_apply,inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul] at e
  have eq : π (T*D) = π (D*T^n) := by
    rw [map_mul,map_mul,map_pow,← hd,← h.ht,← map_mul,← map_pow,← map_mul]
    exact congrArg ρ (by simpa only [mul_assoc] using e)
  obtain ⟨a,ha⟩ := lifts eq
  refine ⟨a,n,fun x z hx => ?_⟩
  have pw : act (T^n) x = z^n • x := by
    rw [map_pow]
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ,End.mul_apply,hx,map_smul,ih,smul_smul,pow_succ']
  rw [← End.mul_apply,← map_mul,ha,map_mul,End.mul_apply,scalar_action,map_mul,
    End.mul_apply,pw,map_smul,smul_smul]

theorem cycle {v : (ZMod N)ˣ} {D : GL I ℂ} (hd : ρ (torus _ v) = π D)
    {l : ℕ} (ord : orderOf (v^2) = l) :
    ∃ z : Fin l → ℂ, Function.Injective z ∧ ∀ (i : Fin l) (x : V), act T x = x →
      act T (act (D^i.val) x) = z i • act (D^i.val) x := by
  have pw (i : Fin l) : ρ (torus _ (v^i.val)) = π (D^i.val) := by rw [map_pow,map_pow,hd,map_pow]
  choose z n e using (fun i => h.rotate (pw i))
  have ev (i : Fin l) (x : V) (hx : act T x = x) :
      act T (act (D^i.val) x) = z i • act (D^i.val) x := by
    simpa using e i x 1 (by simpa using hx)
  refine ⟨z,?_,ev⟩
  intro i j eq
  have iv : ρ (torus _ (v^j.val)⁻¹) = π (D^j.val)⁻¹ := by rw [map_inv,map_inv,pw,map_inv]
  obtain ⟨b,m,inv⟩ := h.rotate iv
  have shifted (k : Fin l) (x : V) (hx : act T x = x) :
      act T (act ((D^j.val)⁻¹ * D^k.val) x) =
        (b * z k ^ m) • act ((D^j.val)⁻¹ * D^k.val) x := by
    rw [map_mul,End.mul_apply]
    exact inv _ _ (ev k x hx)
  obtain ⟨x,nx,tx⟩ := h.vac
  have unit := shifted j x tx
  rw [inv_mul_cancel,map_one,End.one_apply,tx] at unit
  have one : b*z j ^ m = 1 := smul_left_injective ℂ nx (unit.symm.trans (one_smul ℂ x).symm)
  have triv := h.stabilizer ((v^j.val)⁻¹ * v^i.val) ((D^j.val)⁻¹ * D^i.val)
    (by rw [map_mul,map_mul,iv,pw,map_mul]) (fun y hy => by rw [shifted i y hy,eq,one,one_smul])
  rw [mul_pow,inv_pow,inv_mul_eq_one, pow_right_comm v j.val 2,pow_right_comm v i.val 2] at triv
  apply Fin.ext
  subst l
  exact pow_injOn_Iio_orderOf (x := v^2) i.isLt j.isLt triv.symm

end System

end CatLib.TranslationSpectrum
