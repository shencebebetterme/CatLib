/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:58:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusLifts
public import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Cocycles on a punctured sphere

The ordered meridians freely generate before completion and the
remaining puncture has inverse monodromy equal to their product.
Comparison on open subgroups suffices to prescribe the values of
continuous cocycles on all the free meridians.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module groupCohomology adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I B V : Type} [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] {p ℓ : ℕ} [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}

theorem free_cocycle (ρ : Representation ℂ (FreeGroup I) V) (v : I → V) :
    ∃ z : cocycles₁ (Rep.of ρ), ∀ i, z (FreeGroup.of i) = v i := by
  let f (i : I) : Equiv.Perm V := {
    toFun x := ρ (FreeGroup.of i) x + v i
    invFun y := ρ (FreeGroup.of i)⁻¹ (y - v i)
    left_inv x := by dsimp only; rw [add_sub_cancel_right,ρ.inv_self_apply]
    right_inv y := by dsimp only; rw [ρ.self_inv_apply,sub_add_cancel] }
  let h := FreeGroup.lift f
  have aff (g : FreeGroup I) : ∀ u w, h g (u + w) = ρ g u + h g w := by
    induction g using FreeGroup.induction_on with
    | one => intro u w; rw [map_one,map_one]; rfl
    | of i =>
      intro u w
      unfold h
      rw [FreeGroup.lift_apply_of]
      change ρ (FreeGroup.of i) (u+w) + v i = _ + (ρ (FreeGroup.of i) w + v i)
      rw [map_add,add_assoc]
    | inv_of i ih =>
      intro u w
      apply (h (FreeGroup.of i)).injective
      rw [ih,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,ρ.self_inv_apply,
        ← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    | mul g k hg hk =>
      intro u w
      rw [map_mul,map_mul,Equiv.Perm.mul_apply,hk,hg,End.mul_apply,Equiv.Perm.mul_apply]
  refine ⟨⟨fun g => h g 0,(mem_cocycles₁_iff _).mpr ?_⟩,?_⟩
  · intro g k
    change h (g*k) 0 = ρ g (h k 0) + h g 0
    rw [map_mul,Equiv.Perm.mul_apply,← aff,add_zero]
  intro i
  change h (FreeGroup.of i) 0 = v i
  unfold h
  rw [FreeGroup.lift_apply_of]
  change ρ (FreeGroup.of i) 0 + v i = v i
  rw [map_zero,zero_add]

/-- Coefficient-free presentation of the geometric group used for
the sphere test. The last puncture is implicit in the word. -/
structure SpherePresentation (I B : Type) [Group B] [TopologicalSpace B] (p : ℕ) where
  quotient : completion (FreeGroup I) →* B
  comparison : Comparison p quotient
  covers : OnCovers p quotient
  word : List I
  distinct : word.Nodup
  all : ∀ i, i ∈ word

namespace SpherePresentation

variable (S : SpherePresentation I B p)

def map := S.quotient.comp (incl (FreeGroup I))

theorem dense : DenseRange S.map :=
  S.comparison.onto.denseRange.comp (incl_dense _) S.comparison.cont

def gen (i : I) := S.map (FreeGroup.of i)

def last := (S.word.map S.gen).prod

def punctures : Set B := insert S.last (Set.range S.gen)

theorem assign [Finite I] [T2Space B] [FiniteDimensional ℂ V]
    (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom α) (v : I → V) :
    ∃ z : adicCocycles κ.toRingHom α, ∀ i, eval (S.gen i) z = v i := by
  obtain ⟨z,h⟩ := free_cocycle (pull (pull α S.quotient) (incl (FreeGroup I))) v
  obtain ⟨w,d,e⟩ := extend_cocycle (κ := κ) (τ := pull α S.quotient)
    (c.comp S.comparison.cont) z
  obtain ⟨y,a,b⟩ := S.covers.cocycle S.comparison hp c w d
  exact ⟨⟨y,a⟩,fun i => (b _).trans ((e _).trans (h i))⟩

theorem ext {K : Type} [NormedField K] {e : ℂ →+* K} {z w : adicCocycles e α}
    (h : ∀ i, eval (S.gen i) z = eval (S.gen i) w) : z = w := by
  apply adicCocycles.ext
  apply (adicCocycles.continuous z).dense_ext (adicCocycles.continuous w) S.dense
  intro g
  induction g using FreeGroup.induction_on with
  | one => rw [map_one,eval_one,eval_one]
  | of i => exact h i
  | inv_of i ih =>
    rw [map_inv]
    have u := law z (S.gen i)⁻¹ (S.gen i)
    have v := law w (S.gen i)⁻¹ (S.gen i)
    rw [inv_mul_cancel,eval_one,h] at u
    rw [inv_mul_cancel,eval_one] at v
    exact add_left_cancel (u.symm.trans v)
  | mul x y hx hy => rw [map_mul,law,law,hx,hy]

end SpherePresentation

end CatLib.Frobenius.External.Companion
