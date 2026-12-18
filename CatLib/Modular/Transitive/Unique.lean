/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:09:10 +08:00
-/
module

public import CatLib.Modular.Transitive.CyclicDeterminant
public import CatLib.Modular.Transitive.Orbit

/-! # A determinant test for scalar action on the vacuum eigenspace -/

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

def ScalarOnFixed (T Y : GL I ℂ) : Prop :=
  ∃ a : ℂ, ∀ x, act T x = x → act Y x = a • x

namespace System
variable [NeZero N] (h : System ρ S T f)
include h

omit [NeZero N] in
theorem scalar_test {Y : GL I ℂ} (sy : Sign ρ Y) {c : ℂ}
    (unique : ∀ (x : V) (z : ℂ), x ≠ 0 → act T x = x → act Y x = z • x → z = c) :
    ScalarOnFixed T Y := by
  have sqY : π (Y^2) = 1 := by
    obtain ⟨v,hv,e⟩ := sy
    rw [map_pow,← e,← map_pow,← map_pow,hv,map_one,map_one]
  rw [ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar] at sqY
  obtain ⟨b,hb⟩ := sqY
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b:ℂ) (by decide : 0 < (2:ℕ))
  have an : a ≠ 0 := fun e => b.ne_zero (by rw [← ha,e];norm_num)
  refine ⟨c,fun x tx => ?_⟩
  have step (z : ℂ) (hz : z^2 = (b:ℂ)) :
      act Y (act Y x + z • x) = c • (act Y x + z • x) := by
    by_cases ne : act Y x + z • x = 0
    · rw [ne,map_zero,smul_zero]
    have fix : act T (act Y x + z • x) = act Y x + z • x := by
      rw [map_add,map_smul,tx,← End.mul_apply,((h.commuteT sy).symm.map act).eq,End.mul_apply,tx]
    have eig : act Y (act Y x + z • x) = z • (act Y x + z • x) := by
      rw [map_add,map_smul,← End.mul_apply,← map_mul,← sq,← hb,scalar_action,
        smul_add,smul_smul,← sq,hz,add_comm]
    exact (unique _ _ ne fix eig) ▸ eig
  have eq := congrArg₂ (· - ·) (step a ha) (step (-a) (by rw [neg_sq,ha]))
  rw [← map_sub,← smul_sub,add_sub_add_left_eq_sub,← sub_smul,map_smul,smul_comm c] at eq
  have nz : a - -a ≠ 0 := by
    rw [sub_neg_eq_add,← two_mul]
    exact mul_ne_zero two_ne_zero an
  exact smul_right_injective (I → ℂ) nz eq

theorem determinant_test {p m : ℕ} (hp : p.Prime) (hm : N = p*m) (cop : p.Coprime m)
    {v : (ZMod N)ˣ} {D : GL I ℂ} (hd : ρ (torus _ v) = π D)
    (ord : orderOf (v^2) = p/2)
    (det : ∀ χ : {X // Sign ρ X} → ℂ, ∃ F : End ℂ (block T p χ),
      On (block T p χ) D F ∧ LinearMap.det F = 1) :
    ScalarOnFixed T (D^(p/2)) := by
  let l := p/2
  have pos : 0 < l := by have := hp.two_le;unfold l;omega
  have sign : Sign ρ (D^l) := ⟨v^l,by rw [pow_right_comm,show l = orderOf (v^2) from ord.symm,pow_orderOf_eq_one],
    by rw [map_pow,map_pow,hd,map_pow]⟩
  obtain ⟨z,inj,e⟩ := h.cycle hd ord
  apply h.scalar_test sign (c := (Equiv.Perm.sign (finRotate l) : ℂ))
  intro w a nw tw ew
  obtain ⟨χ,x,hx,nx,tx,ex⟩ := h.complete sign nw tw ew p
  obtain ⟨F,on,one⟩ := det χ
  let y : block T p χ := ⟨x,hx⟩
  have li : LinearIndependent ℂ (fun i : Fin l => (F^i.val) y) := by
    apply LinearIndependent.of_comp (block T p χ).subtype
    apply End.eigenvectors_linearIndependent' (act T) z inj
    intro i
    change (act T).HasEigenvector (z i) ((F^i.val) y).val
    rw [on.pow i.val y]
    exact ⟨End.mem_eigenspace_iff.mpr (e i _ tx),
      fun eq => nx (faithful _ (eq.trans (map_zero _).symm))⟩
  have last : (F^l) y = a • y := Subtype.ext ((on.pow l y).trans ex)
  rw [cyclic_det F pos y li (h.bound hp hm cop χ) last,one,mul_one]

end System

end CatLib.TranslationSpectrum
