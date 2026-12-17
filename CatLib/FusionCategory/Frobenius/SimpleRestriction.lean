/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:04:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteRestriction
public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Testing joint restriction on irreducible coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology Constituent Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G J : Type} [Group G] {H : J → Type} [∀ j, Group (H j)] (f : ∀ j, H j →* G)

def JointOn (B : Rep.{0} ℂ G) : Prop :=
  ∀ b : cocycles₁ B, (∀ j, TrivialAlong b (f j)) → H1π B b = 0

private def pushClass {B C : Rep.{0} ℂ G} (p : B →ₗ[ℂ] C)
    (hp : ∀ g x, p (B.ρ g x) = C.ρ g (p x)) (b : cocycles₁ B) : cocycles₁ C :=
  ⟨fun g => p (b g),(mem_cocycles₁_iff _).mpr fun g h => by
    rw [(mem_cocycles₁_iff b).mp b.2,map_add,hp]⟩

private theorem push_local {B C : Rep.{0} ℂ G} (p : B →ₗ[ℂ] C)
    (hp : ∀ g x, p (B.ρ g x) = C.ρ g (p x)) (b : cocycles₁ B)
    (h : ∀ j, TrivialAlong b (f j)) : ∀ j, TrivialAlong (pushClass p hp b) (f j) := by
  intro j
  obtain ⟨x,hx⟩ := h j
  refine ⟨p x,fun g => ?_⟩
  rw [← hp,← map_sub,hx]
  rfl

theorem joint_of_simple_subrepresentations
    (B : Rep.{0} ℂ G) [FiniteDimensional ℂ B] (ss : B.ρ.IsSemisimpleRepresentation)
    (test : ∀ (C : Rep.{0} ℂ G) [FiniteDimensional ℂ C], C.ρ.IsIrreducible →
      ∀ i : C →ₗ[ℂ] B, Function.Injective i → (∀ g x, i (C.ρ g x) = B.ρ g (i x)) → JointOn f C) :
    JointOn f B := by
  suffices ∀ U : Subrepresentation B.ρ, ∀ b : cocycles₁ B,
      (∀ j, TrivialAlong b (f j)) → (∀ g, b g ∈ U) → H1π B b = 0 from
    fun b hb => this ⊤ b hb (fun _ => Submodule.mem_top)
  intro U
  induction d : finrank ℂ U.toSubmodule using Nat.strong_induction_on generalizing U with
  | h d ih =>
    intro b hb mem
    by_cases bot : U = ⊥
    · refine (H1π_eq_zero_iff b).mpr ⟨0,funext fun g => ?_⟩
      change B.ρ g 0 - 0 = b g
      rw [map_zero,sub_zero]
      have h := mem g
      rw [bot] at h
      exact ((Submodule.mem_bot ℂ).mp h).symm
    by_cases atom : IsAtom U
    · obtain ⟨p,i,hp⟩ := split ss U
      let C := Rep.of U.toRepresentation
      let : FiniteDimensional ℂ C := inferInstanceAs (FiniteDimensional ℂ U.toSubmodule)
      have a := test C (irreducible_of_atom atom) U.toSubmodule.subtype
        U.toSubmodule.subtype_injective (fun _ _ => rfl) (pushClass (C := C) p hp b)
        (push_local f (C := C) p hp b hb)
      obtain ⟨x,hx⟩ := (H1π_eq_zero_iff _).mp a
      refine (H1π_eq_zero_iff b).mpr ⟨x.val,funext fun g => ?_⟩
      exact congrArg Subtype.val ((congrFun hx g).trans (i ⟨b g,mem g⟩))
    obtain ⟨W,lt,nz⟩ : ∃ W < U, W ≠ ⊥ := by
      by_contra! no
      exact atom ⟨bot,no⟩
    obtain ⟨p,i,hp⟩ := split ss W
    let K : Subrepresentation B.ρ := {
      toSubmodule := LinearMap.ker p
      apply_mem_toSubmodule := fun g {x} hx => by
        change p (B.ρ g x) = 0
        rw [hp,show p x = 0 from hx,map_zero] }
    have lt' : U ⊓ K < U := by
      apply lt_of_le_of_ne inf_le_left
      intro eq
      apply nz
      apply bot_unique
      intro x hx
      have h : p x = 0 := (inf_eq_left.mp eq) (lt.le hx)
      exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((i ⟨x,hx⟩).symm.trans h))
    let P := W.toSubmodule.subtype.comp p
    have e (g x) : P (B.ρ g x) = B.ρ g (P x) := congrArg Subtype.val (hp g x)
    let Q := LinearMap.id - P
    have u (g x) : Q (B.ρ g x) = B.ρ g (Q x) := by
      change B.ρ g x - P (B.ρ g x) = B.ρ g (x - P x)
      rw [e,map_sub]
    have descend (T : Subrepresentation B.ρ) (lt : T < U) :=
      ih _ ((Submodule.finrank_lt_finrank_of_lt
        (show T.toSubmodule < U.toSubmodule from lt)).trans_eq d) T rfl
    have a := descend W lt (pushClass (C := B) P e b) (push_local f P e b hb)
      (fun g => (p (b g)).property)
    have c := descend (U ⊓ K) lt' (pushClass (C := B) Q u b) (push_local f Q u b hb) (by
      intro g
      refine ⟨U.toSubmodule.sub_mem (mem g) (lt.le (p (b g)).property),?_⟩
      change p (b g - (p (b g) : B)) = 0
      rw [map_sub,i,sub_self])
    obtain ⟨x,hx⟩ := (H1π_eq_zero_iff _).mp a
    obtain ⟨y,hy⟩ := (H1π_eq_zero_iff _).mp c
    refine (H1π_eq_zero_iff b).mpr ⟨x+y,funext fun g => ?_⟩
    change B.ρ g (x+y) - (x+y) = b g
    rw [map_add,add_sub_add_comm,show B.ρ g x - x = P (b g) from congrFun hx g,
      show B.ρ g y - y = b g - P (b g) from congrFun hy g,add_sub_cancel]

theorem joint_of_irreducible_bounded
    (B : Rep.{0} ℂ G) [FiniteDimensional ℂ B] (ss : B.ρ.IsSemisimpleRepresentation)
    (test : ∀ (C : Rep.{0} ℂ G) [FiniteDimensional ℂ C], C.ρ.IsIrreducible →
      finrank ℂ C ≤ finrank ℂ B → JointOn f C) :
    JointOn f B := by
  apply joint_of_simple_subrepresentations f B ss
  intro C _ irr i inj _
  exact test C irr (LinearMap.finrank_le_finrank_of_injective inj)

theorem joint_of_irreducible
    (test : ∀ (C : Rep.{0} ℂ G) [FiniteDimensional ℂ C], C.ρ.IsIrreducible → JointOn f C)
    (B : Rep.{0} ℂ G) [FiniteDimensional ℂ B] (ss : B.ρ.IsSemisimpleRepresentation) :
    JointOn f B :=
  joint_of_irreducible_bounded f B ss fun C _ irr _ => test C irr

end CatLib.Frobenius.Boundary
