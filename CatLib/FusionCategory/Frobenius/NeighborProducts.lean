/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:16:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicShort

/-! # Neither product of two neighboring short differences vanishes

If one product vanishes, the second twist preserves the affine fixed
space of the first. All other generators of a moving packet preserve
it by commutation. This contradicts full affine support on the packet.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

def preservesKernel {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (A : V →ₗ[ℂ] W) : Subgroup G where
  carrier := {g | ∀ z, A (ρ g z) = 0 ↔ A z = 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh z := by
    rw [map_mul,End.mul_apply]
    exact (hg _).trans (hh _)
  inv_mem' {g} hg z := by
    have h := hg (ρ g⁻¹ z)
    rwa [← End.mul_apply (ρ g),← map_mul,mul_inv_cancel,map_one,End.one_apply,iff_comm] at h

theorem kernel_commute (ρ : Representation ℂ G V) {g h : G} (c : Commute g h) :
    g ∈ preservesKernel ρ (ρ h - 1) := by
  intro z
  rw [← End.mul_apply,← ((c.map ρ).sub_right (Commute.one_right _)).eq,End.mul_apply]
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  have t := congrArg (ρ g⁻¹) h
  rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,map_zero] at t

theorem kernel_kill (ρ : Representation ℂ G V) {A : End ℂ V} {g : G}
    (e : A * (ρ g - 1) = 0) : g ∈ preservesKernel ρ A :=
  fun z => by rw [kill_fixed ρ e]

end

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem packet_span {W : Type} [AddCommGroup W] [Module ℂ W]
    {p q : S} (gap : CyclicGap p q) (A : (B × ℂ) →ₗ[ℂ] W) (t : S)
    (zero : A (v t) = 0)
    (keep : ∀ i, packetStep n r p q i ∈ preservesKernel (homogeneous β) A) :
    ∀ u, A u = 0 := by
  let N := packet n r p q
  have : N.Normal := packet_normal_next w.ok gap w.level
  have le : N ≤ preservesKernel (homogeneous β) A := by
    rw [show N = Subgroup.closure (Set.range (packetStep n r p q)) from rfl,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact keep i
  let L : Subrepresentation (part B N) := {
    toSubmodule := LinearMap.ker (A.comp (LinearMap.inl ℂ B ℂ))
    apply_mem_toSubmodule := by
      intro g z hz
      have e := (le g.property (z,0)).mpr hz
      change A (B.ρ g.val z - (0 : ℂ) • β g.val,0) = 0 at e
      rw [zero_smul,sub_zero] at e
      exact e }
  have top : L = ⊤ := by
    apply full_support β N w.irr
    · rintro ⟨y,hy⟩
      exact w.fail (packet_detect_next B β w.ok w.size w.localize w.level w.irr gap y
        (fun i => hy (motion_mem i)))
    refine ⟨x t,fun g => ?_⟩
    have z := (le g.property (v t)).mpr zero
    change A (B.ρ g.val (x t) - (1 : ℂ) • β g.val,1) = 0 at z
    rw [one_smul] at z
    have e := sub_eq_zero.mpr (z.trans zero.symm)
    change A (_, (1 : ℂ)) - A (x t,(1 : ℂ)) = 0 at e
    rw [← map_sub,Prod.mk_sub_mk,sub_self] at e
    exact e
  rintro ⟨y,c⟩
  have e : A (y-c • x t,0) = 0 := show y-c • x t ∈ L.toSubmodule by rw [top]; trivial
  rw [show (y,c) = (y-c • x t,(0 : ℂ)) + c • v t by ext <;> simp,map_add,map_smul,e,zero,
    smul_zero,add_zero]

theorem kernel_packet {p q : S} (gap : CyclicGap p q) (A : End ℂ (B × ℂ)) (t u : S)
    (zero : A (v t) = 0) (hit : A (v u) ≠ 0)
    (keep : ∀ i, packetStep n r p q i ∈ preservesKernel (homogeneous β) A) : False :=
  hit (w.packet_span gap A t zero keep _)

theorem moves_next {a b c d : S} (ab : CyclicGap a b) (bc : CyclicGap b c) (cd : CyclicGap c d)
    (hit : F a c (v a) ≠ 0) (hit' : F b d (v d) ≠ 0) :
    T b d ∉ preservesKernel (homogeneous β) (F a c) ∧
    T a c ∉ preservesKernel (homogeneous β) (F b d) := by
  have h := ab.ne
  have j := bc.ne
  have k := cd.ne
  constructor
  · intro z
    apply w.kernel_packet cd (F a c) b a (w.support _ _ _ h.symm j) hit
    intro i
    refine (preservesKernel _ _).mul_mem (kernel_commute _ ?_) ((preservesKernel _ _).inv_mem ?_)
    · exact commute_of_separated w.ok (by unfold Separated; grind)
    by_cases e : i = b
    · subst i; exact z
    exact kernel_commute _ (commute_of_separated w.ok
      (CyclicGap.sep ab bc e (CyclicGap.two w.size bc cd).symm))
  intro z
  apply w.kernel_packet ab (F b d) c d (w.support _ _ _ j.symm k) hit'
  intro i
  refine (preservesKernel _ _).mul_mem ?_ ((preservesKernel _ _).inv_mem (kernel_commute _ ?_))
  · by_cases e : i = c
    · subst i; rw [both_swap n r c a]; exact z
    exact kernel_commute _ (commute_of_separated w.ok
      (CyclicGap.sep bc cd e (CyclicGap.two w.size ab bc)))
  exact commute_of_separated w.ok (by unfold Separated; grind)

theorem moves_homogeneous {a b c d : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) :
    T b d ∉ preservesKernel (homogeneous β) (F a c) ∧
    T a c ∉ preservesKernel (homogeneous β) (F b d) :=
  w.moves_next (.inl ab) (.inl bc) (.inl cd) (w.short ab bc).1 (w.short bc cd).2

theorem products {a b c d : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) :
    F a c * F b d ≠ 0 ∧ F b d * F a c ≠ 0 :=
  ⟨fun h => (w.moves_homogeneous ab bc cd).1 (kernel_kill _ h),
   fun h => (w.moves_homogeneous ab bc cd).2 (kernel_kill _ h)⟩

end WindowWitness

theorem lift_kernel {G : Type} [Group G] {C : Rep.{0} ℂ G}
    (γ : cocycles₁ C) {g h : G} {z : C}
    (hg : (homogeneous γ g - 1 : End ℂ (C × ℂ)) (z,1) = 0)
    (hh : (homogeneous γ h - 1 : End ℂ (C × ℂ)) (z,1) = 0)
    (keep : g ∈ preservesKernel C.ρ (C.ρ h - 1)) :
    g ∈ preservesKernel (homogeneous γ) (homogeneous γ h - 1) := by
  let τ := homogeneous γ
  have fix : τ g (z,1) = (z,1) := sub_eq_zero.mp hg
  have lin (a : G) (y : C) : τ a (y,0) = (C.ρ a y,0) := by
    change (C.ρ a y - (0 : ℂ) • γ a, (0 : ℂ)) = _
    rw [zero_smul,sub_zero]
  have sub (y : C) : (τ h - 1 : End ℂ (C × ℂ)) (y,0) = ((C.ρ h - 1) y,0) := by
    rw [LinearMap.sub_apply,lin,End.one_apply,Prod.mk_sub_mk,sub_self]
    rfl
  change (τ h - 1 : End ℂ (C × ℂ)) (z,1) = 0 at hh
  rintro ⟨y,c⟩
  change (τ h - 1 : End ℂ (C × ℂ)) (τ g (y,c)) = 0 ↔ (τ h - 1 : End ℂ (C × ℂ)) (y,c) = 0
  rw [show (y,c) = (y-c • z,(0 : ℂ)) + c • (z,1) by ext <;> simp,
    map_add (τ g),lin,map_smul,fix,map_add,map_add,sub,sub,map_smul,hh,smul_zero,
    add_zero,add_zero,Prod.mk_eq_zero,Prod.mk_eq_zero]
  exact and_congr (keep _) Iff.rfl

def MovesNeighbors {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (orderedMoving (n := n) r 1 S) V) : Prop :=
  ∀ a b c d : S, Gap a b → Gap b c → Gap c d →
    T b d ∉ preservesKernel τ (τ (T a c) - 1) ∧
    T a c ∉ preservesKernel τ (τ (T b d) - 1)

theorem WindowWitness.moves_neighbors (w : WindowWitness B β x) : MovesNeighbors B.ρ := by
  intro a b c d ab bc cd
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b,c,d} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      have := Finset.card_insert_le a ({b,c,d} : Finset S)
      have : ({b,c,d} : Finset S).card ≤ 3 := Finset.card_le_three
      have := w.size
      omega)
  simp at hi
  have l := w.support a c i (by grind) (by grind)
  have t := w.support b d i (by grind) (by grind)
  have h := w.moves_homogeneous ab bc cd
  exact ⟨fun e => h.1 (lift_kernel β t l e),fun e => h.2 (lift_kernel β l t e)⟩
end CatLib.Frobenius.External.Chord
