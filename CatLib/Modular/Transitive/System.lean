/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:05:19 +08:00
-/
module

public import CatLib.Modular.Transitive.TorusWord
public import CatLib.Modular.Transitive.Lift

/-! # Diagonal involutions of the finite modular representation -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Matrix Module
open scoped MatrixGroups Classical
open CongruenceProjection MulAut
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I → ℂ
local notation "π" => ProjGenLinGroup.mk
local notation "sc" => GeneralLinearGroup.scalar I

variable {N : ℕ} [NeZero N]

def Sign (ρ : SL(2,ZMod N) →* PGL(I,ℂ)) (X : GL I ℂ) : Prop :=
  ∃ v : (ZMod N)ˣ, v^2 = 1 ∧ ρ (torus _ v) = π X

/-- The spectral and permutation properties needed for the determinant argument. -/
structure System (ρ : SL(2,ZMod N) →* PGL(I,ℂ)) (S T : GL I ℂ) (f : I → ℂ) : Prop where
  hs : ρ (inversion (ZMod N)) = π S
  ht : ρ (upper 1) = π T
  odd : Nat.Coprime 2 N
  val : T.val = Matrix.diagonal f
  per : T^N = 1
  vac : ∃ x, x ≠ 0 ∧ act T x = x
  short : ∀ p m : ℕ, p.Prime → N = p*m →
    ∃ s : Finset ℂ, 2*s.card < p ∧ ∀ i, f i ^ m ∈ s
  transit : ∀ i j, f i = f j → ∃ (X : GL I ℂ) (a : ℂ), Sign ρ X ∧ a ≠ 0 ∧
    ∀ x : I → ℂ, act X x i = a * x j
  stabilizer : ∀ v X, ρ (torus _ v) = π X →
    (∀ x, act T x = x → act T (act X x) = act X x) → v^2 = 1

theorem mirror_power (S T : GL I ℂ) (m : ℕ) :
    (S*T*S⁻¹)^m = S*T^m*S⁻¹ := by rw [← conj_apply,← map_pow,conj_apply]

namespace System

variable {ρ : SL(2,ZMod N) →* PGL(I,ℂ)} {S T : GL I ℂ} {f : I → ℂ}
    (h : System ρ S T f)
include h

omit [NeZero N] in
theorem commute {X : GL I ℂ} (a : Sign ρ X) {Z : GL I ℂ} (ord : Z^N = 1)
    (im : ∃ y, ρ y = π Z) : Commute X Z := by
  obtain ⟨v,e,hv⟩ := a
  obtain ⟨y,hy⟩ := im
  exact coprime_lift π (fun _ => ProjGenLinGroup.mk_eq_one.mp)
    (by rw [← hv,← hy];exact (torus_central e y).map ρ) h.odd
    (by rw [← hv,← map_pow,← map_pow,e,map_one,map_one]) (by rw [← map_pow,ord,map_one])

omit [NeZero N] in
theorem commuteT {X : GL I ℂ} (a : Sign ρ X) : Commute X T :=
  h.commute a h.per ⟨_,h.ht⟩

omit [NeZero N] in
theorem commuteB {X : GL I ℂ} (a : Sign ρ X) : Commute X (S*T*S⁻¹) :=
  h.commute a (by rw [mirror_power,h.per,mul_one,mul_inv_cancel])
    ⟨inversion _ * upper 1 * (inversion _)⁻¹,by simp only [map_mul,map_inv,h.hs,h.ht]⟩

theorem pair {X Y : GL I ℂ} (a : Sign ρ X) (b : Sign ρ Y) : Commute X Y := by
  obtain ⟨v,_,hv⟩ := b
  obtain ⟨i,j,k,l,e⟩ := word v 1 ⟨(v:ZMod N)-1,by simp⟩
  have eq := congrArg ρ e
  simp only [map_mul,map_pow,map_inv,Nat.cast_one,h.hs,h.ht,hv] at eq
  obtain ⟨c,hc⟩ := lifts (show π Y = π (T^i * (S*T*S⁻¹)^j * T^k * (S*T*S⁻¹)^l) by
    simpa only [map_pow,map_mul,map_inv] using eq.symm)
  rw [hc]
  exact Commute.mul_right (Subgroup.mem_center_iff.mp
    (ProjGenLinGroup.mk_eq_one.mp (ProjGenLinGroup.mk_scalar _)) X)
    (((((h.commuteT a).pow_right i).mul_right ((h.commuteB a).pow_right j)).mul_right
      ((h.commuteT a).pow_right k)).mul_right ((h.commuteB a).pow_right l))

end System

end CatLib.TranslationSpectrum
