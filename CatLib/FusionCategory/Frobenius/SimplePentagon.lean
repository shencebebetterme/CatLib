/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:39:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RankThreeCentralizer

/-! # Irreducible pentagons in dimension three -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module Reflection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V

def Keeps (A : M) (L : Submodule ℂ V) := ∀ x ∈ L, A x ∈ L

structure SimpleFive (A B C D E : M) : Prop where
  ac : Commute A C
  bd : Commute B D
  ce : Commute C E
  da : Commute D A
  eb : Commute E B
  simple : ∀ L, Keeps A L → Keeps B L → Keeps C L → Keeps D L → Keeps E L → L = ⊥ ∨ L = ⊤

variable {A B C D E : End ℂ V}

theorem SimpleFive.rot (h : SimpleFive A B C D E) : SimpleFive B C D E A :=
  ⟨h.bd,h.ce,h.da,h.eb,h.ac,fun L b c d e a => h.simple L a b c d e⟩

theorem keeps_eigen {X Y : M} (h : Commute X Y) (a : ℂ) : Keeps X (Y.eigenspace a) := by
  intro x hx
  rw [End.mem_eigenspace_iff,← End.mul_apply,h.symm.eq,End.mul_apply,End.mem_eigenspace_iff.mp hx,
    map_smul]

theorem proper_eigen {Y : M} (h : ¬ Scalar Y) (a : ℂ) : Y.eigenspace a ≠ ⊤ := by
  intro e
  apply h
  exact ⟨a,LinearMap.ext fun x => End.mem_eigenspace_iff.mp
    (show x ∈ Y.eigenspace a by rw [e]; trivial)⟩

variable [FiniteDimensional ℂ V]

theorem stable_line {L : Submodule ℂ V} (line : finrank ℂ L = 1)
    {Y : M} (h : Keeps Y L) : ∃ a : ℂ, L ≤ Y.eigenspace a := by
  have := finrank_pos_iff.mp (show 0 < finrank ℂ L by omega)
  obtain ⟨v,nv⟩ := exists_ne (0 : L)
  obtain ⟨a,e⟩ := exists_smul_eq_of_finrank_eq_one line nv ⟨Y v,h _ v.property⟩
  have t : a • v.val = Y v := congrArg Subtype.val e
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨b,f⟩ := exists_smul_eq_of_finrank_eq_one line nv (⟨x,hx⟩ : L)
  rw [End.mem_eigenspace_iff,← show b • v.val = x from congrArg Subtype.val f,map_smul,← t,
    smul_comm]

/-- In dimension three a nonscalar operator has either an eigenline
or a one-dimensional image after subtracting a scalar. -/
theorem common_line {X : M} (dim : finrank ℂ V = 3) (ns : ¬ Scalar X) :
    ∃ L : Submodule ℂ V, finrank ℂ L = 1 ∧ ∀ Y, Commute Y X → Keeps Y L := by
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  obtain ⟨a,ha⟩ := End.exists_eigenvalue X
  let T := X - a • 1
  have e : LinearMap.ker T = X.eigenspace a := by
    ext v
    exact mem_shift.trans End.mem_eigenspace_iff.symm
  have ne : LinearMap.range T ≠ ⊥ := fun h => ns ⟨_,sub_eq_zero.mp (LinearMap.range_eq_bot.mp h)⟩
  have nz := mt Submodule.finrank_eq_zero.mp ne
  have pos := mt Submodule.finrank_eq_zero.mp (show X.eigenspace a ≠ ⊥ from ha)
  have eq := LinearMap.finrank_range_add_finrank_ker T
  rw [e] at eq
  by_cases line : finrank ℂ (X.eigenspace a) = 1
  · exact ⟨_,line,fun _ c => keeps_eigen c a⟩
  refine ⟨LinearMap.range T,by omega,?_⟩
  rintro Y comm _ ⟨v,rfl⟩
  have c : Commute Y T := comm.sub_right ((Commute.one_right _).smul_right _)
  exact ⟨Y v,LinearMap.congr_fun c.symm.eq v⟩

theorem SimpleFive.crossing (h : SimpleFive A B C D E) (dim : finrank ℂ V = 3)
    (nc : ¬ Scalar C) (nd : ¬ Scalar D) : ¬ Commute C D := by
  intro cd
  obtain ⟨L,line,keep⟩ := common_line dim nc
  have nz : L ≠ ⊥ := fun e => by rw [e,finrank_bot] at line; omega
  have lt : L ≠ ⊤ := fun e => by rw [e,finrank_top] at line; omega
  have notB : ¬ Keeps B L := fun b =>
    (h.simple L (keep _ h.ac) b (keep _ (Commute.refl C)) (keep _ cd.symm) (keep _ h.ce.symm)).elim nz lt
  obtain ⟨x,dx⟩ := stable_line line (keep _ cd.symm)
  obtain ⟨y,ey⟩ := stable_line line (keep _ h.ce.symm)
  let P := D.eigenspace x
  let Q := E.eigenspace y
  have small : P < ⊤ := lt_top_iff_ne_top.mpr (proper_eigen nd x)
  have big : L < P ⊓ Q := lt_of_le_of_ne (le_inf dx ey) (by
    intro e
    apply notB
    rw [e]
    exact fun v hv => ⟨keeps_eigen h.bd x v hv.1,keeps_eigen h.eb.symm y v hv.2⟩)
  have sub : P ≤ Q := by
    by_contra fail
    have u := Submodule.finrank_lt_finrank_of_lt big
    have t := Submodule.finrank_lt_finrank_of_lt small
    rw [finrank_top] at t
    have := Submodule.finrank_lt_finrank_of_lt (show P ⊓ Q < P from
      lt_of_le_of_ne inf_le_left (fun e => fail (inf_eq_left.mp e)))
    omega
  have ep : Keeps E P := fun v hv => by
    rw [show E v = y • v from End.mem_eigenspace_iff.mp (sub hv)]
    exact P.smul_mem _ hv
  exact (h.simple P (keeps_eigen h.da.symm x) (keeps_eigen h.bd x) (keeps_eigen cd x)
    (keeps_eigen (Commute.refl _) x) ep).elim (fun e => nz (bot_unique (dx.trans e.le))) small.ne

theorem SimpleFive.first (h : SimpleFive A B C D E) (dim : finrank ℂ V = 3)
    (a : cyclotomic A) (na : ¬ Scalar A) (nc : ¬ Scalar C) (nd : ¬ Scalar D) :
    ScalarPlusRankOne A := by
  by_contra bad
  exact h.crossing dim nc nd (regular_commute dim.le a na bad h.ac h.da.symm)

end CatLib.Frobenius.RankOneUpdate
