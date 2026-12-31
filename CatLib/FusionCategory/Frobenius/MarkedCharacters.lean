/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:34:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CuspComplement
public import CatLib.FusionCategory.Frobenius.RefinedExponent
public import CatLib.FusionCategory.Frobenius.GeneratedFields
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite

/-! # Root characters of a marked line -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


abbrev Base (k : Type) [Field k] [Algebra k N] (x : N) := fixedField k (pt x)
abbrev Γ (k : Type) [Field k] [Algebra k N] (x : N) := Gal(N/Base k x)

def outside (k : Type) [Field k] [Algebra k N] (x : N) : Set (Γ k x) :=
  {g | ∃ U : ValuationSubring N, constants k U ∧ U.valuation x = 1 ∧
    U.valuation (1-x) = 1 ∧ g ∈ Axis.stabilizing (Base k x) U}

theorem fixes_scalar (g : Γ k x) (a : k) :
    g (algebraMap k N a) = algebraMap k N a :=
  g.commutes (⟨_,(Base k x).algebraMap_mem a⟩ : Base k x)

theorem fixes_x (g : Γ k x) : g x = x := g.commutes (⟨x,adjoin k x⟩ : Base k x)

theorem kn_open {L : Type} [Field L] [Algebra L N] [Algebra.IsAlgebraic L N]
    (D : Subgroup Gal(N/L)) (y : N) (h : ∀ g : Gal(N/L), g y = y → g ∈ D) :
    IsOpen (D : Set Gal(N/L)) := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := L) y)
  apply Subgroup.isOpen_mono _ (IntermediateField.fixingSubgroup_isOpen
    (IntermediateField.adjoin L ({y} : Set N)))
  exact fun g hg => h g ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hg y
    (IntermediateField.subset_adjoin _ _ (mem_singleton y)))

variable [IsAlgClosed k]

theorem multiplier (pos : 0 < m) (nz : y ≠ 0) (mem : y ^ m ∈ Base k x) (g : Γ k x) :
    ∃ c : k, g y = algebraMap k N c * y := by
  have e : g y ^ m = y ^ m := (map_pow g _ _).symm.trans
    (g.commutes (⟨_,mem⟩ : Base k x))
  exact Diagonal.root_ratio pos (Units.mk0 _ ((map_ne_zero_iff _ g.injective).mpr nz))
    (Units.mk0 _ nz) e

theorem character (pos : 0 < m) (nz : y ≠ 0) (mem : y ^ m ∈ Base k x) :
    ∃ f : Γ k x →* rootsOfUnity m N, ∀ g, g y = (f g).val.val * y := by
  have : NeZero m := ⟨pos.ne'⟩
  let u (g : Γ k x) : rootsOfUnity m N := rootsOfUnity.mkOfPowEq (g y / y) (by
    rw [div_pow,← map_pow,show g (y^m) = y^m from g.commutes (⟨_,mem⟩ : Base k x),
      div_self (pow_ne_zero m nz)])
  have e (g : Γ k x) : g y = (u g).val.val * y := (div_mul_cancel₀ _ nz).symm
  refine ⟨MonoidHom.mk' u (fun g h => ?_),e⟩
  obtain ⟨c,eq⟩ := multiplier pos nz mem h
  apply rootsOfUnity.coe_injective
  apply mul_right_cancel₀ nz
  change (u (g*h)).val.val * y = (u g).val.val * (u h).val.val * y
  rw [← e,mul_assoc,← e,AlgEquiv.mul_apply,eq,map_mul,fixes_scalar,e g,mul_left_comm]

theorem fixes_unit (pos : 0 < m) (nz : y ≠ 0) (mem : y ^ m ∈ Base k x)
    (h : constants k U) (un : U.valuation (y ^ m) = 1)
    {g : Γ k x} (a : g ∈ Axis.stabilizing (Base k x) U) : g y = y := by
  obtain ⟨c,e⟩ := multiplier pos nz mem g
  rw [map_pow] at un
  have v := (pow_left_inj₀ zero_le zero_le pos.ne').mp (un.trans (one_pow m).symm)
  have small := a.2 y ((U.valuation_le_one_iff _).mp v.le)
  by_contra ne
  have nc : c - 1 ≠ 0 := sub_ne_zero.mpr fun hc => ne (by rw [e,hc,map_one,one_mul])
  rw [e,← sub_one_mul,← map_one (algebraMap k N),← map_sub,map_mul,h.val nc,v,
    one_mul] at small
  exact lt_irrefl _ small

omit [IsAlgClosed k] in
theorem unity_order (a : rootsOfUnity m N) : a ^ m = 1 := OneMemClass.coe_eq_one.mp a.prop

omit [IsAlgClosed k] in
theorem unity_coprime {p : ℕ} (pos : 0 < m) (d : ¬ p ∣ m) :
    ¬ p ∣ Nat.card (rootsOfUnity m N) := by
  have : NeZero m := ⟨pos.ne'⟩
  rw [← IsCyclic.exponent_eq_card]
  exact fun h => d (h.trans (Monoid.exponent_dvd_of_forall_pow_eq_one unity_order))

variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}

structure Tower (p : ℕ) (π : Γ k x →* P) : Prop where
  prime : p.Prime
  away : Away p P
  continuous : Continuous π
  surj : Surjective π
  tame : TameKernel p π (outside k x)
  dense : ∃ (A : Type) (_ : Group A) (_ : Group.FG A) (s : A →* P), DenseRange s

structure Stage (p : ℕ) (N : Type) [Field N] (H C : OpenNormalSubgroup P) (m : ℕ) : Prop
    extends Refined H C m (rootsOfUnity m N) where
  pos : 0 < m
  cop : ¬ p ∣ m

omit [IsAlgClosed k] in
theorem Tower.stage (t : Tower p π) (H : OpenNormalSubgroup P) :
    ∃ C m, Stage p N H C m := by
  obtain ⟨A,_,_,s,hs⟩ := t.dense
  let m := Nat.card (P ⧸ H.toSubgroup)
  have pos : 0 < m := Nat.card_pos
  have : NeZero m := ⟨pos.ne'⟩
  obtain ⟨C,h⟩ := refine_exponent s hs H (D := rootsOfUnity m N) unity_order
  exact ⟨C,m,h,pos,t.away.order t.prime H⟩

variable [IsGalois (Base k x) N]

theorem Stage.root (s : Stage p N H C m) (a : Tower p π) (nz : y ≠ 0)
    (mem : y ^ m ∈ Base k x) (un : ∀ U : ValuationSubring N, U.valuation x = 1 →
      U.valuation (1-x) = 1 → U.valuation (y^m) = 1) :
    y ∈ IntermediateField.fixedField (C.toSubgroup.comap π) := by
  obtain ⟨f,e⟩ := character s.pos nz mem
  have ker (g : Γ k x) : g ∈ f.ker ↔ g y = y := by
    rw [MonoidHom.mem_ker,e]
    refine ⟨fun h => by rw [h]; exact one_mul _,fun h => rootsOfUnity.coe_injective ?_⟩
    exact mul_right_cancel₀ nz (h.trans (one_mul _).symm)
  have le : C.toSubgroup.comap π ≤ f.ker := by
    apply s.toRefined.restrict a.continuous a.surj a.tame a.prime (unity_coprime s.pos s.cop) f
      (kn_open _ y fun g => (ker g).mpr)
    rintro g ⟨U,c,u,v,b⟩
    exact (ker g).mpr (fixes_unit s.pos nz mem c (un U u v) b)
  exact (IntermediateField.mem_fixedField_iff _ _).mpr fun g h => (ker g).mp (le h)

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
