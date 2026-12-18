/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:06:10 +08:00
-/
module

public import CatLib.Modular.Transitive.System

/-! # Common eigenspaces of diagonal involutions -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Matrix Module
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false

theorem joint {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {J : Type*} (F : J → End ℂ W) (pair : ∀ i j, Commute (F i) (F j))
    (U : Submodule ℂ W) (ne : ∃ w ∈ U, w ≠ 0) (st : ∀ i, ∀ w ∈ U, F i w ∈ U) :
    ∃ (χ : J → ℂ) (w : W), w ∈ U ∧ w ≠ 0 ∧ ∀ i, F i w = χ i • w := by
  let P (A : Submodule ℂ W) := A ≤ U ∧ (∃ w ∈ A, w ≠ 0) ∧ ∀ i, ∀ w ∈ A, F i w ∈ A
  obtain ⟨A,⟨le,⟨w,hw,nz⟩,cl⟩,min⟩ := exists_minimalFor_of_wellFoundedLT P id
    ⟨U,le_rfl,ne,st⟩
  have all (i : J) : ∃ c : ℂ, F i w = c • w := by
    obtain ⟨c,v,n,vm,eq⟩ := chosen (F i) A nz hw (cl i)
    let B := A ⊓ (F i).eigenspace c
    have pb : P B := ⟨inf_le_left.trans le,⟨v,⟨vm,End.mem_eigenspace_iff.mpr eq⟩,n⟩,
      fun j x hx => ⟨cl j x hx.1,stable (pair i j) hx.2⟩⟩
    have inc : A ≤ B := min pb inf_le_left
    exact ⟨c,End.mem_eigenspace_iff.mp (inc hw).2⟩
  choose χ hc using all
  exact ⟨χ,w,le hw,nz,hc⟩

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I → ℂ
local notation "π" => ProjGenLinGroup.mk
local notation "sc" => GeneralLinearGroup.scalar I

variable {N : ℕ}

variable {ρ : SL(2,ZMod N) →* PGL(I,ℂ)} {S T : GL I ℂ} {f : I → ℂ}

def block (T : GL I ℂ) (p : ℕ) (χ : {X // Sign ρ X} → ℂ) : Submodule ℂ (V) :=
  (act (T^p)).eigenspace 1 ⊓ ⨅ X, (act X.val).eigenspace (χ X)

theorem mem_block {p : ℕ} {χ : {X // Sign ρ X} → ℂ} {x : V} :
    x ∈ block T p χ ↔ act (T^p) x = x ∧ ∀ X, act X.val x = χ X • x := by
  simp only [block,Submodule.mem_inf,Submodule.mem_iInf,End.mem_eigenspace_iff,one_smul]

theorem block_stable {p : ℕ} {χ : {X // Sign ρ X} → ℂ} {Y : GL I ℂ}
    (tp : Commute (T^p) Y) (ps : ∀ X, Sign ρ X → Commute X Y) :
    ∀ x ∈ block T p χ, act Y x ∈ block T p χ := by
  intro x hx
  rw [block,Submodule.mem_inf,Submodule.mem_iInf] at hx ⊢
  exact ⟨stable (tp.map act) hx.1,fun X => stable ((ps _ X.2).map act) (hx.2 X)⟩

namespace System
variable (h : System ρ S T f)
include h

theorem entry (n : ℕ) (x : V) (i : I) : act (T^n) x i = f i ^ n * x i := by
  change ((T^n).val *ᵥ x) i = _
  rw [Units.val_pow_eq_pow_val,h.val,diagonal_pow,mulVec_diagonal]
  rfl

theorem complete [NeZero N] {Y : GL I ℂ} (hy : Sign ρ Y) {w : V} (nw : w ≠ 0)
    (tw : act T w = w) {z : ℂ} (ew : act Y w = z • w) (p : ℕ) :
    ∃ (χ : {X // Sign ρ X} → ℂ) (x : V), x ∈ block T p χ ∧ x ≠ 0 ∧ act T x = x ∧
      act Y x = z • x := by
  let U := (act T).eigenspace 1 ⊓ (act Y).eigenspace z
  have mem : w ∈ U := ⟨End.mem_eigenspace_iff.mpr (by rw [one_smul,tw]),
    End.mem_eigenspace_iff.mpr ew⟩
  obtain ⟨χ,x,⟨tx,yx⟩,nx,all⟩ := joint (fun X : {X // Sign ρ X} => act X.val)
    (fun X Z => (h.pair X.2 Z.2).map act) U ⟨w,mem,nw⟩
    (fun X _ hx => ⟨stable ((h.commuteT X.2).symm.map act) hx.1,
      stable ((h.pair hy X.2).map act) hx.2⟩)
  have hx : (act T).HasEigenvector 1 x := ⟨tx,nx⟩
  exact ⟨χ,x,mem_block.mpr ⟨by rw [map_pow,hx.pow_apply,one_pow,one_smul],all⟩,nx,
    by simpa using hx.apply_eq_smul,End.mem_eigenspace_iff.mp yx⟩

theorem bound {p m : ℕ} (hp : p.Prime) (hm : N = p*m) (cop : p.Coprime m)
    (χ : {X // Sign ρ X} → ℂ) : finrank ℂ (block T p χ) ≤ p/2 := by
  obtain ⟨s,small,vals⟩ := h.short p m hp hm
  let J := {z : s // ∃ j, f j ^ p = 1 ∧ f j ^ m = z.val}
  choose pick spec using (fun z : J => z.property)
  let F : block T p χ →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun x z => x.val (pick z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    apply Subtype.ext
    funext i
    change x.val i = 0
    by_contra ni
    obtain ⟨per,ev⟩ := mem_block.mp x.property
    have pi : f i ^ p = 1 := mul_right_cancel₀ ni
      ((h.entry p x.val i).symm.trans ((congrFun per i).trans (one_mul _).symm))
    let z : J := ⟨⟨_,vals i⟩,i,pi,rfl⟩
    have same : f (pick z) = f i := by
      have nz : f i ≠ 0 := fun e => by simp [e,zero_pow hp.ne_zero] at pi
      have d : orderOf (f (pick z) / f i) ∣ p.gcd m := Nat.dvd_gcd
        (orderOf_dvd_of_pow_eq_one (by rw [div_pow,(spec z).1,pi,div_one]))
        (orderOf_dvd_of_pow_eq_one (by
          rw [div_pow,show f (pick z)^m = f i ^ m from (spec z).2,div_self (pow_ne_zero _ nz)]))
      rw [cop.gcd_eq_one] at d
      exact (div_eq_one_iff_eq nz).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one d))
    obtain ⟨Y,a,sg,nz,e⟩ := h.transit _ _ same
    have zero : x.val (pick z) = 0 := congrFun hx z
    have val := e x.val
    rw [show act Y x.val = _ from ev ⟨Y,sg⟩,Pi.smul_apply,zero,smul_zero] at val
    exact mul_ne_zero nz ni val.symm
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_fintype_fun_eq_card] at le
  have card : Fintype.card J ≤ s.card := (Fintype.card_le_of_injective
    (fun i : J => i.val) Subtype.val_injective).trans_eq (Fintype.card_coe s)
  omega

end System

end CatLib.TranslationSpectrum
