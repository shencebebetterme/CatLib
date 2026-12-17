/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:11:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedLift
public import CatLib.FusionCategory.Frobenius.FiniteRestriction
public import Mathlib.GroupTheory.NoncommCoprod

/-! # Lifting invariant vectors by detection on simple coefficients

Suppose the restrictions to a family of subgroups detect first cohomology
for semisimple coefficients. A fixed vector modulo an invariant subspace
can be lifted one simple quotient at a time. The obstruction at each step
is locally zero if the restrictions have fixed-vector lifting.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module Boundary groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V}

/-- Two commuting subgroups with the lifting property share a fixed lift. -/
theorem FixedLift.commuting (P Q : Subgroup G) (comm : ∀ p : P, ∀ q : Q, Commute p.val q.val)
    (p : FixedLift (ρ.comp P.subtype)) (q : FixedLift (ρ.comp Q.subtype)) :
    FixedLift (ρ.comp (P.subtype.noncommCoprod Q.subtype comm).range.subtype) := by
  let f := P.subtype.noncommCoprod Q.subtype comm
  intro K x hx
  have lp (a : P) : a.val ∈ f.range := ⟨(a,1),mul_one _⟩
  have lq (a : Q) : a.val ∈ f.range := ⟨(1,a),one_mul _⟩
  let A : Subrepresentation (ρ.comp P.subtype) :=
    ⟨K.toSubmodule,fun a => K.apply_mem_toSubmodule ⟨_,lp a⟩⟩
  obtain ⟨y,hy,fy⟩ := p A x (fun a => hx ⟨_,lp a⟩)
  have fix (a : P) : ρ a.val y = y := fy a
  let B : Subrepresentation (ρ.comp Q.subtype) := {
    toSubmodule := K.toSubmodule ⊓ ⨅ a : P, LinearMap.ker (ρ a.val - 1)
    apply_mem_toSubmodule := by
      rintro b v ⟨hv,he⟩
      refine ⟨K.apply_mem_toSubmodule ⟨_,lq b⟩ hv,(Submodule.mem_iInf _).mpr fun a => ?_⟩
      have ha : ρ a.val v - v = 0 := (Submodule.mem_iInf _).mp he a
      change ρ a.val (ρ b.val v) - ρ b.val v = 0
      rw [← End.mul_apply,← map_mul,(comm a b).eq,map_mul,End.mul_apply,sub_eq_zero.mp ha,sub_self] }
  have shift (b : Q) : ρ b.val y - y ∈ B := by
    refine ⟨?_,(Submodule.mem_iInf _).mpr fun a => ?_⟩
    · have h : ρ b.val (y-x) ∈ K := K.apply_mem_toSubmodule ⟨_,lq b⟩ hy
      have e := K.toSubmodule.sub_mem (K.toSubmodule.add_mem h (hx ⟨_,lq b⟩)) hy
      change ρ b.val (y-x) + (ρ b.val x - x) - (y-x) ∈ K.toSubmodule at e
      rwa [map_sub,sub_add_sub_cancel,sub_sub_sub_cancel_right] at e
    · change ρ a.val (ρ b.val y - y) - (ρ b.val y - y) = 0
      rw [map_sub,← End.mul_apply,← map_mul,(comm a b).eq,map_mul,End.mul_apply,fix,sub_self]
  obtain ⟨z,⟨hz,he⟩,fz⟩ := q B y shift
  refine ⟨z,?_,?_⟩
  · exact sub_add_sub_cancel z y x ▸ K.toSubmodule.add_mem hz hy
  rintro ⟨_,⟨⟨a,b⟩,rfl⟩⟩
  have ha : ρ a.val (z-y) - (z-y) = 0 := (Submodule.mem_iInf _).mp he a
  rw [map_sub,fix,sub_sub_sub_cancel_right] at ha
  change ρ (a.val * b.val) z = z
  rw [map_mul,End.mul_apply,show ρ b.val z = z from fz b,sub_eq_zero.mp ha]

variable [FiniteDimensional ℂ V]

private theorem simple_quotient (ρ : Representation ℂ G V) [Nontrivial V] :
    ∃ U : Subrepresentation ρ, U ≠ ⊤ ∧ U.quotient.IsSemisimpleRepresentation := by
  let d (L : Subrepresentation ρ) := finrank ℂ V - finrank ℂ L.toSubmodule
  have hex : ∃ n, ∃ L : Subrepresentation ρ, L ≠ ⊤ ∧ d L = n :=
    ⟨_,⊥,fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h),rfl⟩
  obtain ⟨U,hu,eq⟩ := Nat.find_spec hex
  refine ⟨U,hu,⟨fun W => ?_⟩⟩
  let q := U.toSubmodule.mkQ
  let P : Subrepresentation ρ := {
    toSubmodule := W.toSubmodule.comap q
    apply_mem_toSubmodule := fun g _ hv => W.apply_mem_toSubmodule g hv }
  have le : U ≤ P := by
    intro v hv
    change q v ∈ W
    rw [show q v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hv]
    exact W.toSubmodule.zero_mem
  rcases le.eq_or_lt with h|h
  · suffices W = ⊥ by rw [this]; exact ⟨⊤,isCompl_bot_top⟩
    apply bot_unique
    intro y hy
    obtain ⟨x,rfl⟩ := U.toSubmodule.mkQ_surjective y
    have hx : x ∈ U := h.ge (show x ∈ P from hy)
    exact (Submodule.mem_bot ℂ).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  · have top : P = ⊤ := by
      by_contra ne
      have a := Nat.find_min' hex ⟨P,ne,rfl⟩
      have b := Submodule.finrank_lt_finrank_of_lt (show U.toSubmodule < P.toSubmodule from h)
      have c := P.toSubmodule.finrank_le
      unfold d at eq a
      omega
    suffices W = ⊤ by rw [this]; exact ⟨⊥,isCompl_bot_top.symm⟩
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := U.toSubmodule.mkQ_surjective y
    exact (show x ∈ P by rw [top]; trivial)

/-- Detection only tests semisimple coefficients, even when the
representation in the lifting problem is not known to be semisimple. -/
def Detects (D : Set (Subgroup G)) : Prop :=
  ∀ (B : Rep.{0} ℂ G) [FiniteDimensional ℂ B], B.ρ.IsSemisimpleRepresentation →
    ∀ b : cocycles₁ B, (∀ H ∈ D, TrivialAlong b H.subtype) → H1π B b = 0

theorem Detects.fixedLift {D : Set (Subgroup G)} (det : Detects D)
    (loc : ∀ H ∈ D, FixedLift (ρ.comp H.subtype)) : FixedLift ρ := by
  intro K
  induction K using WellFounded.induction
    (measure (fun U : Subrepresentation ρ => finrank ℂ U.toSubmodule)).wf with
  | h K ih =>
    intro x hx
    by_cases h : K = ⊥
    · subst K
      exact ⟨x,(Submodule.mem_bot ℂ).mpr (sub_self x),
        fun g => sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp (hx g))⟩
    have : Nontrivial K.toSubmodule := K.toSubmodule.nontrivial_iff_ne_bot.mpr
      (fun e => h (Subrepresentation.toSubmodule_injective e))
    obtain ⟨U,ne,ss⟩ := simple_quotient K.toRepresentation
    let q := U.toSubmodule.mkQ
    let B := Rep.of U.quotient
    let : FiniteDimensional ℂ B := inferInstanceAs
      (FiniteDimensional ℂ (K.toSubmodule ⧸ U.toSubmodule))
    let δ (g : G) : K.toSubmodule := ⟨ρ g x - x,hx g⟩
    let b : cocycles₁ B := ⟨fun g => q (δ g),(mem_cocycles₁_iff _).mpr fun g k => by
      change q (δ (g*k)) = q (K.toRepresentation g (δ k)) + q (δ g)
      rw [← map_add]
      apply congrArg q
      apply Subtype.ext
      change ρ (g*k) x - x = ρ g (ρ k x - x) + (ρ g x - x)
      rw [map_sub,map_mul,End.mul_apply,sub_add_sub_cancel]⟩
    have van : H1π B b = 0 := by
      refine det B ss b ?_
      intro H hH
      let W : Subrepresentation (ρ.comp H.subtype) :=
        ⟨K.toSubmodule,fun g => K.apply_mem_toSubmodule g.val⟩
      obtain ⟨y,hy,fy⟩ := loc H hH W x (fun g => hx g.val)
      let z : K.toSubmodule := ⟨x-y,by rw [← neg_sub]; exact K.toSubmodule.neg_mem hy⟩
      refine ⟨q z,fun g => ?_⟩
      change q (K.toRepresentation g.val z) - q z = q (δ g.val)
      rw [← map_sub]
      apply congrArg q
      apply Subtype.ext
      change ρ g.val (x-y) - (x-y) = ρ g.val x - x
      rw [map_sub,show ρ g.val y = y from fy g,sub_sub_sub_cancel_right]
    obtain ⟨v,hv⟩ := (H1π_eq_zero_iff b).mp van
    obtain ⟨z,rfl⟩ := U.toSubmodule.mkQ_surjective v
    let N : Subrepresentation ρ := {
      toSubmodule := U.toSubmodule.map K.toSubmodule.subtype
      apply_mem_toSubmodule := by
        rintro g _ ⟨v,hv,rfl⟩
        exact ⟨K.toRepresentation g v,U.apply_mem_toSubmodule g hv,rfl⟩ }
    have le : N ≤ K := by rintro _ ⟨v,_,rfl⟩; exact v.property
    have lt : N < K := by
      refine lt_of_le_of_ne le fun e => ne (top_unique ?_)
      intro v _
      obtain ⟨y,hy,ey⟩ := e.ge v.property
      exact (show y = v from Subtype.ext ey) ▸ hy
    have shift (g : G) : ρ g (x-z.val) - (x-z.val) ∈ N := by
      have e : q (K.toRepresentation g z) - q z = q (δ g) := congrFun hv g
      refine ⟨δ g - (K.toRepresentation g z - z),?_,?_⟩
      · apply (Submodule.Quotient.mk_eq_zero _).mp
        change q (_ - (_ - _)) = 0
        rw [map_sub,map_sub,e,sub_self]
      · change ρ g x - x - (ρ g z.val - z.val) = _
        rw [map_sub,sub_sub_sub_comm]
    obtain ⟨y,hy,fix⟩ := ih N (Submodule.finrank_lt_finrank_of_lt
      (show N.toSubmodule < K.toSubmodule from lt)) (x-z.val) shift
    exact ⟨y,by rw [show y-x = y-(x-z.val)-z.val by abel]; exact K.toSubmodule.sub_mem (le hy) z.property,fix⟩

end CatLib.Frobenius.Constituent
