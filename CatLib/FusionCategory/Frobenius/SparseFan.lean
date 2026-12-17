/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:26:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArcKernel

/-! # Simultaneous constraints on all twists at one mark

Work in any homogeneous subspace containing the fan fixed space and
the primitives omitting other marks. The nested cut count still holds
in this subspace. This yields one large linear subspace on which each
twist difference takes values on a line fixed by every other twist
of the fan.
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

local notation "K" => markKernel β

open ArcIndex

def SparseFans {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (orderedMoving (n := n) r 1 S) V) : Prop :=
  ∀ a : S, ∃ L : Submodule ℂ V, 2*S.card ≤ finrank ℂ L + 7 ∧
    ∀ i : S, ∃ z : V, (∀ j : S, j ≠ i → (τ (T a j) - 1) z = 0) ∧
      ∀ u ∈ L, ∃ t : ℂ, t • z = (τ (T a i) - 1) u

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem fan_count (size : 6 ≤ S.card) (a : S)
    (L : Submodule ℂ (B × ℂ)) (single : ∀ i, i ≠ a → v i ∈ L)
    (fan : ∀ u, (∀ i, F a i u = 0) → u ∈ L) :
    2*S.card ≤ finrank ℂ L + 6 := by
  let i := point a 2
  have hi : idx a i = 2 := at_point _ (by omega)
  have ne : i ≠ a := by intro h; rw [h,start] at hi; contradiction
  have h := w.arc_count_in size a (k := 2) (by decide) (by omega) L single fan
  have first := step a (k := 0) (by omega) (by omega)
  rw [show point a 0 = a from inj a ((at_point _ (by omega)).trans (start _).symm)] at first
  have hit := (w.hit_next size first (step a (k := 1) (by omega) (by omega))).2
  have t : K (segment a 2) ⊓ L < L := lt_iff_le_not_ge.mpr
    ⟨inf_le_right,fun le => hit ((le (single i ne)).1 a i (start a |>.trans_le (by omega)) hi.le)⟩
  have := Submodule.finrank_lt_finrank_of_lt t
  omega

theorem sparse_fans (size : 6 ≤ S.card) : SparseFans B.ρ := by
  intro a
  let L := ⨅ i : S, (Submodule.span ℂ {F a i (v i)}).comap (F a i)
  have test (u : B × ℂ) : u ∈ L ↔ ∀ i, F a i u ∈ Submodule.span ℂ {F a i (v i)} :=
    Submodule.mem_iInf _
  have single (i : S) (hi : i ≠ a) : v i ∈ L := by
    apply (test _).mpr
    intro j
    by_cases h : i = j
    · subst j
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [w.support _ _ _ hi h]
    exact Submodule.zero_mem _
  have fan (u : B × ℂ) (fix : ∀ i, F a i u = 0) : u ∈ L :=
    (test _).mpr fun i => by rw [fix]; exact Submodule.zero_mem _
  let W := L.comap (LinearMap.inl ℂ B ℂ)
  have proj (i : S) (u : B × ℂ) : (F a i u).2 = 0 := sub_self _
  have lin (i : S) (y : B) : F a i (y,0) = ((B.ρ (T a i) - 1) y,0) := by
    change (B.ρ _ y - (0 : ℂ) • β _,(0 : ℂ)) - (y,0) = (B.ρ _ y - y,0)
    simp
  refine ⟨W,?_,fun i => ⟨(F a i (v i)).1,?_,?_⟩⟩
  · let p := (LinearMap.snd ℂ B ℂ).comp L.subtype
    let f : LinearMap.ker p →ₗ[ℂ] W :=
      ((LinearMap.fst ℂ B ℂ).comp (L.subtype.comp (LinearMap.ker p).subtype)).codRestrict _ (by
        rintro ⟨⟨⟨y,t⟩,hy⟩,ht⟩
        change t = 0 at ht
        subst t
        exact hy)
    have inj : Function.Injective f := by
      rintro ⟨⟨⟨y,t⟩,hy⟩,ht⟩ ⟨⟨⟨z,s⟩,hz⟩,hs⟩ e
      have eq : y = z := congrArg Subtype.val e
      change t = 0 at ht
      change s = 0 at hs
      subst_vars
      rfl
    have := LinearMap.finrank_le_finrank_of_injective inj
    have := LinearMap.finrank_range_add_finrank_ker p
    have r := Submodule.finrank_le (LinearMap.range p)
    rw [finrank_self] at r
    have := w.fan_count size a L single fan
    omega
  · intro j hj
    by_cases ia : i = a
    · subst i
      simp [delta,both_self]
    have h : F a j (F a i (v i)) = 0 := by
      rw [← End.mul_apply,(w.rules.touch _ _ _).eq,End.mul_apply,w.support _ _ _ ia hj.symm,map_zero]
    have q := lin j (F a i (v i)).1
    rw [← proj i (v i),Prod.mk.eta,h] at q
    exact congrArg Prod.fst q.symm
  intro u hu
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp ((test (u,0)).mp hu i)
  rw [lin] at ht
  exact ⟨t,congrArg Prod.fst ht⟩

end WindowWitness
end CatLib.Frobenius.External.Chord
