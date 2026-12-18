/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:53:26 +08:00
-/
module

public import CatLib.Modular.Transitive.Quadratic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Joint eigenvectors and the translation spectrum -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Module Module.End
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p : ℕ} (hp : p.Prime) (s : Finset ℂ) (small : 2*s.card < p)


theorem chosen (T : End ℂ V) (U : Submodule ℂ V) {w : V} (hw : w ≠ 0) (mem : w ∈ U)
    (st : ∀ v ∈ U, T v ∈ U) : ∃ (b : ℂ) (v : V), v ≠ 0 ∧ v ∈ U ∧ T v = b • v := by
  let : Nontrivial U := ⟨⟨⟨w,mem⟩,0,fun e => hw (congrArg Subtype.val e)⟩⟩
  obtain ⟨b,hb⟩ := exists_eigenvalue (T.restrict st)
  obtain ⟨v,hv⟩ := hb.exists_hasEigenvector
  exact ⟨b,v,fun e => hv.2 (Subtype.ext e),v.2,congrArg Subtype.val hv.apply_eq_smul⟩

omit [FiniteDimensional ℂ V] in
theorem stable {M T : End ℂ V} (c : Commute M T) {a : ℂ} {v : V}
    (h : v ∈ M.eigenspace a) : T v ∈ M.eigenspace a := by
  rw [mem_eigenspace_iff] at h ⊢
  rw [← mul_apply,c.eq,mul_apply,h,map_smul]

include hp small in
theorem curve (B C M W : End ℂ V) (inj : Function.Injective W)
    (mc : Commute M C) (mb : Commute M B) (cb : Commute C B)
    (bw : B*W = W*(C*B)) (cw : C*W = W*(M*C)) (mw : M*W = W*M)
    (ev : ∀ (z : ℂ) (v : V), v ≠ 0 → B v = z • v → z ∈ s ∧ z^p = 1)
    {a : ℂ} {w : V} (hw : w ≠ 0) (aw : M w = a • w) : a = 1 := by
  obtain ⟨b,v,hv,vm,vc⟩ := chosen C (M.eigenspace a) hw (mem_eigenspace_iff.mpr aw)
    (fun _ h => stable mc h)
  obtain ⟨z,u,hu,⟨um,uc⟩,ub⟩ := chosen B (M.eigenspace a ⊓ C.eigenspace b) hv
    ⟨vm,mem_eigenspace_iff.mpr vc⟩ (fun _ h => ⟨stable mb h.1,stable cb h.2⟩)
  let x : ℕ → ℂ := Nat.rec z (fun n y => y * (a^n * b))
  have recu (n : ℕ) : x (n+1) = x n * (a^n*b) := rfl
  have orbit (n : ℕ) : ∃ v, v ≠ 0 ∧ M v = a • v ∧ C v = (a^n*b) • v ∧ B v = x n • v := by
    induction n with
    | zero => exact ⟨u,hu,mem_eigenspace_iff.mp um,by simpa using mem_eigenspace_iff.mp uc,ub⟩
    | succ n ih =>
      obtain ⟨v,hv,em,ec,eb⟩ := ih
      refine ⟨W v,fun e => hv (inj (e.trans (map_zero W).symm)),?_,?_,?_⟩
      · rw [← mul_apply,mw,mul_apply,em,map_smul]
      · rw [← mul_apply,cw,mul_apply,mul_apply,ec,map_smul,em,map_smul,map_smul,smul_smul,
          pow_succ',mul_comm _ a, mul_assoc]
      · rw [← mul_apply,bw,mul_apply,mul_apply,eb,map_smul,ec,map_smul,map_smul,smul_smul,recu]
  have vals (n : ℕ) : x n ∈ s ∧ x n ^ p = 1 := by
    obtain ⟨v,hv,_,_,e⟩ := orbit n
    exact ev _ _ hv e
  by_contra ne
  exact quadratic hp s small x (fun n => (vals n).1) (fun n => (vals n).2) a b ne recu

include hp small in
theorem linear (B W : End ℂ V) (inj : Function.Injective W) (a : ℂ)
    (bw : ∀ v, B (W v) = a • W (B v))
    (ev : ∀ (z : ℂ) (v : V), v ≠ 0 → B v = z • v → z ∈ s ∧ z^p = 1)
    [Nontrivial V] : a = 1 := by
  obtain ⟨b,hb⟩ := exists_eigenvalue B
  obtain ⟨u,hu⟩ := hb.exists_hasEigenvector
  have vals (n : ℕ) : b * a^n ∈ s ∧ (b * a^n) ^ p = 1 := by
    suffices ∃ v : V, v ≠ 0 ∧ B v = (b * a^n) • v from
      this.elim fun _ h => ev _ _ h.1 h.2
    induction n with
    | zero => exact ⟨u,hu.2,by simpa using hu.apply_eq_smul⟩
    | succ n ih =>
      obtain ⟨v,hv,e⟩ := ih
      exact ⟨W v,fun e => hv (inj (e.trans (map_zero W).symm)),by
        rw [bw,e,map_smul,smul_smul,pow_succ,mul_comm a,mul_assoc]⟩
  have bp : b^p = 1 := by simpa using (vals 0).2
  have nz : b ≠ 0 := by intro e; simp [e,zero_pow hp.ne_zero] at bp
  have ap : a^p = 1 := by simpa [mul_pow,bp] using (vals 1).2
  by_contra ne
  have ord : orderOf a = p := ((Nat.dvd_prime hp).mp
    (orderOf_dvd_of_pow_eq_one ap)).resolve_left (mt orderOf_eq_one_iff.mp ne)
  obtain ⟨i,hi,j,hj,ij,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range p) (t := s) (f := fun n => b * a^n)
    (by rw [Finset.card_range];omega) (fun n _ => (vals n).1)
  have eq := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hp.pos,ap⟩).pow_eq_pow_iff_modEq.mp
    (mul_left_cancel₀ nz e)
  rw [ord,Nat.ModEq,Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
    Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at eq
  exact ij eq

end CatLib.TranslationSpectrum
