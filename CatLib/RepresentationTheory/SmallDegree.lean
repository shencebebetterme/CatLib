/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:22:16 +08:00
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Ring.GeomSum

/-! # Faithful representations of exponent-p groups of degree less than p -/

@[expose] public section
noncomputable section
namespace CatLib.SmallDegree
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k V : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {p : ℕ}

theorem moving_eigenvalue (T : End k V) (hp : 0 < p) (e : T ^ p = 1) (ne : T ≠ 1) :
    ∃ a : k, a ≠ 1 ∧ T.HasEigenvalue a := by
  let W := LinearMap.range (T - 1)
  have hn : W ≠ ⊥ := fun h => ne (sub_eq_zero.mp (LinearMap.range_eq_bot.mp h))
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  have stable (x : V) (h : x ∈ W) : T x ∈ W := by
    obtain ⟨y,rfl⟩ := h
    exact ⟨T y,by simp⟩
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (T.restrict stable)
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  have nz : (x : V) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have ev : T (x : V) = a • (x : V) := congrArg Subtype.val hx.apply_eq_smul
  refine ⟨a,?_,End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr ev,nz⟩⟩
  rintro rfl
  rw [one_smul] at ev
  have h (i : ℕ) : (T^i) (x : V) = x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',End.mul_apply,ih,ev]
  have hz : (∑ i ∈ Finset.range p, T^i) (x : V) = 0 := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy,← End.mul_apply,geom_sum_mul,e,sub_self,LinearMap.zero_apply]
  rw [LinearMap.sum_apply] at hz
  simp only [h,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul k] at hz
  exact nz ((smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hp.ne'))

variable {G : Type*} [Group G] (ρ : G →* End k V)

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] in
theorem central_det {z : G} (hc : z ∈ Subgroup.center G) (hd : z ∈ commutator G)
    (a : k) : a ^ finrank k ((ρ z).eigenspace a) = 1 := by
  let W := (ρ z).eigenspace a
  have stable (g : G) (x : V) (hx : x ∈ W) : ρ g x ∈ W := by
    apply End.mem_eigenspace_iff.mpr
    have e := End.mem_eigenspace_iff.mp hx
    have comm : z * g = g * z := (Subgroup.mem_center_iff.mp hc g).symm
    rw [← End.mul_apply,← map_mul,comm,map_mul,End.mul_apply,e,map_smul]
  let r : G →* End k W := {
    toFun g := (ρ g).restrict (stable g)
    map_one' := by ext x; simp
    map_mul' := by intros; ext x; simp }
  have e : r z = a • 1 := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (End.mem_eigenspace_iff.mp x.property)
  have det : LinearMap.det (r z) = 1 := congrArg Units.val
    (MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker
      (LinearMap.det.comp r).toHomUnits hd))
  rw [e,LinearMap.det_smul,map_one,mul_one] at det
  exact det

/-- A faithful representation of dimension below p forces a finite group of
exponent dividing p to be abelian. No irreducibility hypothesis is needed. -/
theorem commutative [Finite G] (hp : p.Prime) (exp : ∀ g : G, g ^ p = 1)
    (small : finrank k V < p) (faith : ∀ g : G, ρ g = 1 → g = 1) :
    IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : IsPGroup p G := isPGroup_iff_pow_pow_eq_one.mpr fun g => ⟨1,by simpa using exp g⟩
  have := hg.isNilpotent
  rw [← commutator_eq_bot_iff]
  by_contra h
  obtain ⟨z,⟨hd,hc⟩,hz⟩ := (commutator G ⊓ Subgroup.center G).bot_or_exists_ne_one.resolve_left
    (Group.IsNilpotent.inf_center_ne_bot_of_normal h)
  have pow : (ρ z)^p = 1 := by rw [← map_pow,exp,map_one]
  obtain ⟨a,ha,ev⟩ := moving_eigenvalue (ρ z) hp.pos pow (mt (faith z) hz)
  have ap : a ^ p = 1 := by
    obtain ⟨v,hv⟩ := (ev.pow p).exists_hasEigenvector
    have e := hv.apply_eq_smul
    rw [pow,End.one_apply] at e
    exact smul_left_injective k hv.2 (e.symm.trans (one_smul k v).symm)
  have o := (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr ap)).resolve_left
    (fun e => ha (orderOf_eq_one_iff.mp e))
  let W := (ρ z).eigenspace a
  have dvd : p ∣ finrank k W := o ▸ orderOf_dvd_iff_pow_eq_one.mpr (central_det ρ hc hd a)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ev
  exact (not_lt.mpr (Nat.le_of_dvd (finrank_pos (R := k) (M := W)) dvd))
    (lt_of_le_of_lt W.finrank_le small)

end CatLib.SmallDegree
