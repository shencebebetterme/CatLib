/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:24:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketNormal
public import CatLib.FusionCategory.Frobenius.HomogeneousAction

/-! # Restriction to the subgroup moving one packet detects a boundary class -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage TwistQuotient groupCohomology Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem normal_fixed {G : Type} [Group G] {A : Rep.{0} ℂ G}
    (irr : A.ρ.IsIrreducible) (b : cocycles₁ A) (bad : H1π A b ≠ 0)
    (N : Subgroup G) [norm : N.Normal] (v : A) (h : N ≤ fixesNegative b v) :
    ∀ w, N ≤ fixesNegative b w := by
  let L : Subrepresentation A.ρ := {
    toSubmodule := {
      carrier := {x | ∀ g ∈ N, A.ρ g x = x}
      zero_mem' := fun g _ => map_zero _
      add_mem' := fun {x y} hx hy g hg => by rw [map_add,hx g hg,hy g hg]
      smul_mem' := fun t x hx g hg => by rw [map_smul,hx g hg] }
    apply_mem_toSubmodule := by
      intro g x hx y hy
      have a := hx (g⁻¹*y*g) (norm.conj_mem' _ hy _)
      rw [← End.mul_apply,← map_mul,show y*g = g*(g⁻¹*y*g) by group,map_mul,End.mul_apply,a] }
  rcases eq_bot_or_eq_top L with e|e
  · exfalso
    apply bad
    refine (H1π_eq_zero_iff b).mpr ⟨v,funext fun g => ?_⟩
    have t : transform b g v - v ∈ L.toSubmodule := by
      intro y hy
      have f (x : G) (hx : x ∈ N) : transform b x v = v := by
        change A.ρ x v - b x = v
        rw [← show A.ρ x v - v = b x from h hx,sub_sub_cancel]
      have z : transform b y (transform b g v) = transform b g v := by
        rw [← Equiv.Perm.mul_apply,← map_mul,show y*g = g*(g⁻¹*y*g) by group,
          map_mul,Equiv.Perm.mul_apply,f _ (norm.conj_mem' _ hy _)]
      change A.ρ y (transform b g v) - b y = transform b g v at z
      change A.ρ y (transform b g v - v) = transform b g v - v
      rw [map_sub,eq_add_of_sub_eq z,eq_add_of_sub_eq (show A.ρ y v - v = b y from h hy)]
      abel
    rw [e] at t
    have d : A.ρ g v - b g = v := sub_eq_zero.mp t
    exact sub_eq_iff_eq_add.mpr ((eq_add_of_sub_eq d).trans (add_comm _ _))
  intro w g hg
  have a : A.ρ g w = w := (show w ∈ L.toSubmodule by rw [e]; trivial) g hg
  have c : A.ρ g v = v := (show v ∈ L.toSubmodule by rw [e]; trivial) g hg
  change A.ρ g w - w = b g
  rw [← show A.ρ g v - v = b g from h hg,a,c,sub_self,sub_self]

variable {n r : ℕ} {S : Finset ℕ} {p q : S}
local notation "T" => bothEnds (S := S) n r
local notation "P" => orderedMoving (n := n) r 1 S
variable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) (b : cocycles₁ B)
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)

include ok size hb

theorem omitted (m : S) :
    ∃ v : B, ∀ i j : S, i ≠ m → j ≠ m → T i j ∈ fixesNegative b v := by
  obtain ⟨v,h⟩ := local_edges B b ok size hb (S.erase m.val)
    (Finset.card_erase_lt_of_mem m.property)
  refine ⟨v,fun i j a c => ?_⟩
  have mem (x : S) (e : x ≠ m) : x.val ∈ S.erase m.val :=
    Finset.mem_erase.mpr ⟨fun t => e (Subtype.ext t),x.property⟩
  rcases lt_trichotomy i j with ij|e|ji
  · rw [both_lt ij]
    exact h i j ij (mem i a) (mem j c)
  · rw [e,both_self]; exact Subgroup.one_mem _
  rw [both_swap,both_lt ji]
  exact h j i ji (mem j c) (mem i a)

theorem packet_detect_next (hr : 0 < r) (irr : B.ρ.IsIrreducible) (gap : CyclicGap p q)
    (v : B) (h : ∀ i : S, packetStep n r p q i ∈ fixesNegative b v) : H1π B b = 0 := by
  by_contra bad
  have := packet_normal_next ok gap hr
  have le : packet n r p q ≤ fixesNegative b v := by
    rw [packet,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  obtain ⟨w,hw⟩ := omitted B b ok size hb p
  have all := normal_fixed irr b bad _ v le w
  have step (i : S) (a : i ≠ p) : T i p ∈ fixesNegative b w := by
    have m := (fixesNegative b w).mul_mem (all (motion_mem i)) (hw i q a gap.ne.symm)
    rwa [packetStep,inv_mul_cancel_right] at m
  apply bad
  apply global_of_edges B b w
  intro i j ij
  change edge n r i j ∈ fixesNegative b w
  rw [← both_lt ij]
  by_cases a : i = p
  · subst i; rw [both_swap]; exact step j ij.ne.symm
  by_cases c : j = p
  · subst j; exact step i a
  exact hw _ _ a c

theorem packet_detect (hr : 0 < r) (irr : B.ρ.IsIrreducible) (gap : Gap p q)
    (v : B) (h : ∀ i : S, packetStep n r p q i ∈ fixesNegative b v) : H1π B b = 0 :=
  packet_detect_next B b ok size hb hr irr (.inl gap) v h

end CatLib.Frobenius.External.Chord
