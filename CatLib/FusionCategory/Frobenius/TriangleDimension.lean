/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:52:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralSquare
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.FieldTheory.Separable

/-! # The dimension obstruction for a rigid triple in rank three

Simple spectra would give three conjugation differences of rank at
least six. Two images intersect in dimension at least four inside the
trace-zero hyperplane. Rigidity would put the intersection in the
image of the third centralizer, of dimension at most three.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module External
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)

def changeBy (g : G) : End ℂ (End ℂ V) := ρ.linHom ρ g - 1

private theorem centralizer_le (d : finrank ℂ V = 3) {g : G}
    (p : Periodic ρ g) (h : ¬ ScalarPlusRankOne (ρ g)) :
    finrank ℂ (LinearMap.ker (changeBy ρ g)) ≤ 3 := by
  obtain ⟨n,hn,per⟩ := p
  rw [map_pow] at per
  let A : End ℂ V := ρ g
  have simple : A.IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) (n := n) (Nat.cast_ne_zero.mpr hn.ne')
        one_ne_zero).squarefree
    simp [A,per]
  let S := ⋃ z : ℂ, (A.eigenspace z : Set V)
  have span : Submodule.span ℂ S = ⊤ := by
    simpa [S, Submodule.span_iUnion] using simple.iSup_eigenspace_eq_top
  obtain ⟨v,hv,total,independent⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let b := Basis.mk independent (le_of_eq (total.trans span).symm)
  let K := LinearMap.ker (changeBy ρ g)
  let D : K →ₗ[ℂ] (Fin (finrank ℂ (Submodule.span ℂ S)) → ℂ) :=
    { toFun T i := b.repr (T.val (b i)) i
      map_add' := fun T U => by ext i; simp
      map_smul' := fun t T => by ext i; simp }
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro T ht
    have comm : A * T.val = T.val * A := by
      have fix : ρ g * (T.val * ρ g⁻¹) = T.val := sub_eq_zero.mp T.property
      have eq := congrArg (fun U => U * ρ g) fix
      rw [mul_assoc,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at eq
      exact eq
    apply Subtype.ext
    apply b.ext
    intro i
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hv i)
    have vec : A.HasEigenvector z (b i) := ⟨by simpa [b] using hz,b.ne_zero i⟩
    have small : finrank ℂ (A.eigenspace z) = 1 := by
      have nz : 0 < finrank ℂ (A.eigenspace z) := finrank_pos_iff.mpr ((A.eigenspace z).nontrivial_iff_ne_bot.mpr (show A.eigenspace z ≠ ⊥ from
        End.hasEigenvalue_of_hasEigenvector vec))
      by_contra ne
      have t := LinearMap.finrank_range_add_finrank_ker (A - z • 1)
      have ker : LinearMap.ker (A - z • 1) = A.eigenspace z := by
        ext x
        rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,sub_eq_zero,
          End.mem_eigenspace_iff]
      rw [ker] at t
      obtain ⟨u,φ,e⟩ := factor (A - z • 1) (by omega)
      apply h
      obtain ⟨w,hw⟩ := ((End.hasEigenvalue_of_hasEigenvector vec).pow n).exists_hasEigenvector
      have root := hw.apply_eq_smul
      rw [show A^n = 1 from per,End.one_apply] at root
      refine ⟨z,n,u,φ,hn,smul_left_injective ℂ hw.2
        (root.symm.trans (one_smul ℂ _).symm),?_⟩
      rw [← e,add_sub_cancel]
    have mem : T.val (b i) ∈ A.eigenspace z := by
      rw [End.mem_eigenspace_iff,← End.mul_apply,comm,End.mul_apply,vec.apply_eq_smul,map_smul]
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one small
      (x := ⟨b i,vec.1⟩) (fun eq => b.ne_zero i (congrArg Subtype.val eq)) ⟨_,mem⟩
    have eq : c • b i = T.val (b i) := congrArg Subtype.val hc
    have a : b.repr (T.val (b i)) i = 0 := congrFun ht i
    rw [← eq] at a
    simp at a
    rw [← eq,a,zero_smul]
    rfl
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have rk : finrank ℂ (Submodule.span ℂ S) = 3 := by rw [span,finrank_top,d]
  simpa only [finrank_pi,Fintype.card_fin,rk] using le

theorem rigid_triple (d : finrank ℂ V = 3) {x y : G}
    (px : Periodic ρ x) (py : Periodic ρ y) (p : Periodic ρ (x*y))
    (rig : LinearMap.range (changeBy ρ x) ⊓ LinearMap.range (changeBy ρ (x*y)) ≤
      (LinearMap.ker (changeBy ρ y)).map (changeBy ρ x)) :
    ScalarPlusRankOne (ρ x) ∨ ScalarPlusRankOne (ρ y) ∨ ScalarPlusRankOne (ρ (x*y)) := by
  by_contra! bad
  obtain ⟨a,b,c⟩ := bad
  let X := LinearMap.range (changeBy ρ x)
  let Z := LinearMap.range (changeBy ρ (x*y))
  have bound (g : G) (hg : Periodic ρ g) (no : ¬ ScalarPlusRankOne (ρ g)) :
      6 ≤ finrank ℂ (LinearMap.range (changeBy ρ g)) := by
    have k := centralizer_le ρ d hg no
    have t := LinearMap.finrank_range_add_finrank_ker (changeBy ρ g)
    rw [Module.finrank_linearMap,d] at t
    omega
  have trace (g : G) : LinearMap.range (changeBy ρ g) ≤ LinearMap.ker (LinearMap.trace ℂ V) := by
    rintro _ ⟨T,rfl⟩
    change LinearMap.trace ℂ V (ρ.linHom ρ g T - T) = 0
    rw [map_sub,trace_conjugate,sub_self]
  have lt : X ⊔ Z < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun eq => ?_
    have le : X ⊔ Z ≤ LinearMap.ker (LinearMap.trace ℂ V) := sup_le (trace _) (trace _)
    rw [eq] at le
    have z : LinearMap.trace ℂ V 1 = 0 := le Submodule.mem_top
    rw [LinearMap.trace_one,d] at z
    norm_num at z
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top,Module.finrank_linearMap,d] at dim
  have lo : 6 ≤ finrank ℂ X := bound _ px a
  have hi : 6 ≤ finrank ℂ Z := bound _ p c
  have sum := Submodule.finrank_sup_add_finrank_inf_eq X Z
  have up : finrank ℂ ↥(X ⊓ Z) ≤ 3 :=
    (Submodule.finrank_mono rig).trans ((Submodule.finrank_map_le _ _).trans (centralizer_le ρ d py b))
  omega

end CatLib.Frobenius.RankOneUpdate
