/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:24:40 +08:00
-/
module

public import CatLib.Modular.Transitive.System

/-! # Trace vanishing for the split regular conjugacy classes -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Matrix CongruenceProjection
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false

theorem split_regular {K : Type*} [Field K] (v : Kˣ) (ne : v^2 ≠ 1) :
    ∃ P : SL(2,K), inversion K * upper ((v:K)+(↑v⁻¹:K)) * P = P * CongruenceProjection.diagonal v := by
  let a := (v:K)
  let b := (↑v⁻¹:K)
  have e : a*b = 1 := v.mul_inv
  have nz : a-b ≠ 0 := sub_ne_zero.mpr (fun h => ne (Units.ext
    (show a^2 = 1 by rw [sq];exact (congrArg (a * ·) h).trans e)))
  let z := (a-b)⁻¹
  have det : (a-b)*z = 1 := mul_inv_cancel₀ nz
  refine ⟨⟨!![-1,-z;a,b*z],by
    rw [Matrix.det_fin_two_of];linear_combination det⟩,?_⟩
  apply Subtype.ext
  change !![0,-1;1,0]*!![1,a+b;0,1]*!![-1,-z;a,b*z] = !![-1,-z;a,b*z]*!![a,0;0,b]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · ring
  · linear_combination e
  · linear_combination z * e

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I → ℂ
local notation "π" => ProjGenLinGroup.mk
local notation "sc" => GeneralLinearGroup.scalar I

theorem projective_trace {X Y P : GL I ℂ} (e : π (X*P) = π (P*Y))
    (zero : Y.val.trace = 0) : X.val.trace = 0 := by
  have eq : π X = π (P*Y*P⁻¹) := by rw [map_mul,← e,map_mul,map_inv,mul_inv_cancel_right]
  obtain ⟨a,rfl⟩ := lifts eq
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,← smul_eq_diagonal_mul,
    trace_smul,Units.val_mul,trace_mul_comm,← Units.val_mul,inv_mul_cancel_left,zero,smul_zero]

theorem trace_zero {N : ℕ} [NeZero N] {S T : GL I ℂ}
    (ρ : SL(2,ZMod N) →* PGL(I,ℂ)) (hs : ρ (inversion (ZMod N)) = π S)
    (ht : ρ (upper 1) = π T) (a : ZMod N)
    (split : ∃ v : (ZMod N)ˣ, v^2 ≠ 1 ∧ a = (v:ZMod N)+(↑v⁻¹:ZMod N))
    [Fact N.Prime]
    (zero : ∀ v : (ZMod N)ˣ, v^2 ≠ 1 →
      ∃ Y : GL I ℂ, ρ (CongruenceProjection.diagonal v) = π Y ∧ Y.val.trace = 0) :
    (S*T^a.val).val.trace = 0 := by
  obtain ⟨v,nv,rfl⟩ := split
  obtain ⟨P,hp⟩ := split_regular v nv
  obtain ⟨X,hx⟩ := ProjGenLinGroup.mk_surjective (ρ P)
  obtain ⟨Y,hy,tr⟩ := zero v nv
  apply projective_trace (P := X) _ tr
  rw [map_mul,map_mul,map_pow,map_mul,hx,← hs,← ht,← hy,← map_pow,upper_pow,
    one_mul,ZMod.natCast_zmod_val,← map_mul,← map_mul,hp,map_mul]

end CatLib.TranslationSpectrum
