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

private theorem stable_line {L : Submodule ℂ V} (line : finrank ℂ L = 1)
    {Y : M} (h : Keeps Y L) : ∃ a : ℂ, L ≤ Y.eigenspace a := by
  have := finrank_pos_iff.mp (show 0 < finrank ℂ L by omega)
  obtain ⟨v,nv⟩ := exists_ne (0 : L)
  obtain ⟨a,e⟩ := exists_smul_eq_of_finrank_eq_one line nv ⟨Y v,h _ v.property⟩
  have t : a • v.val = Y v := congrArg Subtype.val e
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨b,f⟩ := exists_smul_eq_of_finrank_eq_one line nv (⟨x,hx⟩ : L)
  rw [End.mem_eigenspace_iff,← show b • v.val = x from congrArg Subtype.val f,map_smul,← t,
    smul_comm]

private theorem shift_line {X : M} (ns : ¬ Scalar X) (r : ScalarPlusRankOne X) :
    ∃ L : Submodule ℂ V, finrank ℂ L = 1 ∧ ∀ Y, Commute Y X → Keeps Y L := by
  obtain ⟨a,m,u,f,_,_,e⟩ := r
  let T := X - a • 1
  have eq : T = f.smulRight u := by unfold T; rw [e,add_sub_cancel_left]
  have ne : LinearMap.range T ≠ ⊥ := fun h => ns ⟨_,sub_eq_zero.mp (LinearMap.range_eq_bot.mp h)⟩
  have nz := mt Submodule.finrank_eq_zero.mp ne
  have le : LinearMap.range T ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨v,rfl⟩
    rw [eq]
    exact Submodule.mem_span_singleton.mpr ⟨f v,rfl⟩
  have nu : u ≠ 0 := by
    intro z
    apply ne
    rw [eq,z]
    simp
  have one := (Submodule.finrank_mono le).trans_eq (finrank_span_singleton nu)
  refine ⟨LinearMap.range T,le_antisymm one (Nat.one_le_iff_ne_zero.mpr nz),?_⟩
  rintro Y comm _ ⟨v,rfl⟩
  have c : Commute Y T := comm.sub_right ((Commute.one_right _).smul_right _)
  exact ⟨Y v,LinearMap.congr_fun c.symm.eq v⟩

theorem SimpleFive.first (h : SimpleFive A B C D E) (dim : finrank ℂ V = 3)
    (a : cyclotomic A) (c : cyclotomic C) (na : ¬ Scalar A) (nc : ¬ Scalar C)
    (nd : ¬ Scalar D) (ne : ¬ Scalar E) : ScalarPlusRankOne A := by
  by_contra bad
  have cd := regular_commute dim.le a na bad h.ac h.da.symm
  have rank : ScalarPlusRankOne C := by
    by_contra fail
    have ae := regular_commute dim.le c nc fail h.ac.symm h.ce
    have de := regular_commute dim.le c nc fail cd h.ce
    let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
    obtain ⟨z,hz⟩ := End.exists_eigenvalue E
    exact (h.simple _ (keeps_eigen ae z) (keeps_eigen h.eb.symm z) (keeps_eigen h.ce z)
      (keeps_eigen de z) (keeps_eigen (Commute.refl E) z)).elim hz (proper_eigen ne z)
  obtain ⟨L,line,keep⟩ := shift_line nc rank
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

end CatLib.Frobenius.RankOneUpdate
