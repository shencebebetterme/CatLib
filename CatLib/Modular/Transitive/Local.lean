/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:10:10 +08:00
-/
module

public import CatLib.Modular.Transitive.Unique

/-! # Central characters of local modular groups on the vacuum eigenspace -/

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

def Quiet (ρ : SL(2,ZMod N) →* PGL(I,ℂ)) (T : GL I ℂ) (v : (ZMod N)ˣ) : Prop :=
  ∃ X, ρ (torus _ v) = π X ∧ ScalarOnFixed T X

theorem Quiet.one : Quiet ρ T 1 := ⟨1,by simp,1,fun x _ => by simp⟩

theorem Quiet.mul {v w : (ZMod N)ˣ} (a : Quiet ρ T v) (b : Quiet ρ T w) : Quiet ρ T (v*w) := by
  obtain ⟨X,hx,c,ec⟩ := a
  obtain ⟨Y,hy,d,ed⟩ := b
  exact ⟨X*Y,by rw [map_mul,map_mul,hx,hy,map_mul],d*c,fun x tx => by
    rw [map_mul,End.mul_apply,ed x tx,map_smul,ec x tx,smul_smul]⟩

theorem Quiet.scalar {v : (ZMod N)ˣ} (a : Quiet ρ T v) {X : GL I ℂ}
    (hx : ρ (torus _ v) = π X) : ScalarOnFixed T X := by
  obtain ⟨Y,hy,c,ec⟩ := a
  obtain ⟨b,rfl⟩ := lifts (hx.symm.trans hy)
  exact ⟨(b:ℂ)*c,fun x tx => by rw [map_mul,End.mul_apply,scalar_action,ec x tx,smul_smul]⟩

namespace System
variable [NeZero N] (h : System ρ S T f)
include h

omit [NeZero N] in
theorem separate {p m : ℕ} (hm : N = p*m) (cop : p.Coprime m) :
    Commute (T^p) ((S*T*S⁻¹)^m) := by
  apply coprime_lift π (fun _ => ProjGenLinGroup.mk_eq_one.mp) _ cop.symm
  · rw [← map_pow,← pow_mul,← hm,h.per,map_one]
  · rw [← map_pow,← pow_mul,mul_comm m,← hm,mirror_power,h.per,mul_one,mul_inv_cancel,map_one]
  have com : Commute (CongruenceProjection.upper (p:ZMod N)) (CongruenceProjection.lower (-(m:ZMod N))) := by
    have zero : (p:ZMod N)*m = 0 := by rw [← Nat.cast_mul,← hm,ZMod.natCast_self]
    apply Subtype.ext
    change !![1,(p:ZMod N);0,1]*!![1,0;-(m:ZMod N),1] = !![1,0;-(m:ZMod N),1]*!![1,(p:ZMod N);0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,zero,mul_comm (m:ZMod N)]
  rw [mirror_power,map_mul,map_mul,map_pow,map_pow,map_inv,← h.ht,← h.hs,← map_pow,← map_pow,
    CongruenceProjection.upper_pow,CongruenceProjection.upper_pow,one_mul,one_mul,← map_inv,
    ← map_mul,← map_mul,opposite]
  exact com.map ρ

theorem local_sign {p m : ℕ} (hp : p.Prime) (hm : N = p*m) (cop : p.Coprime m)
    (v : (ZMod N)ˣ) (locality : ∃ k : ZMod N, 1+(m:ZMod N)^2*k = (v:ZMod N))
    (per : v^p = v) (ord : orderOf (v^2) = p/2) : Quiet ρ T (v^(p/2)) := by
  obtain ⟨i,j,k,l,e⟩ := word v m locality
  let A := T^m
  let B := (S*T*S⁻¹)^m
  let D := (A^i * B^j * A^k * B^l)^p
  have ha : ρ (CongruenceProjection.upper (m:ZMod N)) = π A := by
    unfold A
    rw [map_pow,← h.ht,← map_pow,CongruenceProjection.upper_pow,one_mul]
  have hb : ρ (CongruenceProjection.inversion _ * CongruenceProjection.upper (m:ZMod N) *
      (CongruenceProjection.inversion _)⁻¹) = π B := by
    unfold B
    rw [mirror_power,map_mul,map_mul,map_inv,h.hs,ha,map_mul,map_mul,map_inv]
  have hd : ρ (torus _ v) = π D := by
    have eq := congrArg ρ e
    rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,ha,hb] at eq
    unfold D
    rw [map_pow,map_mul,map_mul,map_mul,map_pow π A i,map_pow π B j,map_pow π A k,map_pow π B l,eq,← map_pow,← map_pow,per]
  refine ⟨D^(p/2),by rw [map_pow,map_pow,hd,map_pow π D (p/2)],h.determinant_test hp hm cop hd ord ?_⟩
  intro χ
  let U := block T p χ
  have sa : ∀ x ∈ U, act A x ∈ U := block_stable (((Commute.refl T).pow_left p).pow_right m)
    (fun _ a => (h.commuteT a).pow_right m)
  have sb : ∀ x ∈ U, act B x ∈ U := block_stable (h.separate hm cop)
    (fun _ a => (h.commuteB a).pow_right m)
  let X : End ℂ U := (act A).restrict sa
  let Y : End ℂ U := (act B).restrict sb
  have x : On U A X := fun _ => rfl
  have y : On U B Y := fun _ => rfl
  have xp := x.period (show A^p = 1 by unfold A;rw [← pow_mul,mul_comm,← hm,h.per])
  have yp := y.period (show B^p = 1 by
    unfold B;rw [← pow_mul,mul_comm,← hm,mirror_power,h.per,mul_one,mul_inv_cancel])
  refine ⟨_,((((x.pow i).mul (y.pow j)).mul (x.pow k)).mul (y.pow l)).pow p,?_⟩
  simp only [map_pow,map_mul,mul_pow,pow_right_comm _ i p,pow_right_comm _ j p,
    pow_right_comm _ k p,pow_right_comm _ l p]
  rw [xp,yp];simp

end System

end CatLib.TranslationSpectrum
