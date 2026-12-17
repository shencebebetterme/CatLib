/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:41:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalCocycle
public import Mathlib.Basic.Complex.Basic

/-! # Restricting a cohomology class to a finite cover

Average a primitive over the finite quotient. The primitive is only
assumed to exist on the kernel. This applies to the ordered cover of
a colored configuration, with no semisimplicity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {G H K : Type} [Group G] [Group H] [Group K]
    {A : Rep.{0} ℂ G}

abbrev pull (A : Rep.{0} ℂ G) (f : H →* G) : Rep.{0} ℂ H := Rep.of (A.ρ.comp f)

def restrict (b : cocycles₁ A) (f : H →* G) : cocycles₁ (pull A f) :=
  ⟨fun h => b (f h), (mem_cocycles₁_iff _).mpr fun g h => by
    rw [map_mul]
    exact (mem_cocycles₁_iff b).mp b.2 _ _⟩

def TrivialAlong (b : cocycles₁ A) (f : H →* G) : Prop :=
  ∃ x : A, ∀ h, A.ρ (f h) x - x = b (f h)

theorem trivialAlong_iff (b : cocycles₁ A) (f : H →* G) :
    TrivialAlong b f ↔ H1π (pull A f) (restrict b f) = 0 := by
  rw [H1π_eq_zero_iff]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,funext hx⟩,fun ⟨x,hx⟩ => ⟨x,congrFun hx⟩⟩

theorem restrict_comp (b : cocycles₁ A) (f : H →* G) (g : K →* H) :
    TrivialAlong (restrict b f) g ↔ TrivialAlong b (f.comp g) := Iff.rfl

variable (b : cocycles₁ A)

theorem average [Finite H] (q : G →* H) (hq : Function.Surjective q)
    (x : A) (hx : ∀ g, q g = 1 → A.ρ g x - x = b g) :
    H1π A b = 0 := by
  let := Fintype.ofFinite H
  let v (g : G) : A := A.ρ g x - b g
  have translate (g h : G) : A.ρ g (v h) = v (g*h) + b g := by
    dsimp only [v]
    rw [map_sub,map_mul,Module.End.mul_apply,(mem_cocycles₁_iff b).mp b.2]
    abel
  have same (g h : G) (e : q g = q h) : v g = v h := by
    have hh : v (h⁻¹ * g) = x := by
      unfold v
      rw [← hx _ (by rw [map_mul,map_inv,e,inv_mul_cancel]),sub_sub_cancel]
    have ht := translate h (h⁻¹*g)
    rw [hh,mul_inv_cancel_left] at ht
    exact (eq_sub_of_add_eq ht.symm)
  choose s hs using hq
  let t := ∑ i : H, v (s i)
  let N : ℂ := Fintype.card H
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (H1π_eq_zero_iff b).mpr ⟨N⁻¹ • t,funext fun g => ?_⟩
  have he : A.ρ g t = t + N • b g := by
    have h (i : H) : v (g * s i) = v (s (q g * i)) :=
      same _ _ (by rw [map_mul,hs,hs])
    unfold t
    simp only [map_sum,translate,h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ]
    rw [show (∑ i : H, v (s (q g * i))) = ∑ i : H, v (s i) from
      Equiv.sum_comp (Equiv.mulLeft (q g)) (fun i => v (s i))]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
  change A.ρ g (N⁻¹ • t) - N⁻¹ • t = b g
  rw [map_smul,he,smul_add,inv_smul_smul₀ hn,add_sub_cancel_left]

theorem finite_restriction [Finite H] (q : G →* H)
    (h : TrivialAlong b q.ker.subtype) : H1π A b = 0 := by
  obtain ⟨x,hx⟩ := h
  refine average b q.rangeRestrict q.rangeRestrict_surjective x ?_
  intro g hg
  exact hx ⟨g,MonoidHom.mem_ker.mpr (congrArg Subtype.val hg)⟩

theorem finite_vanishing [Finite G] : H1π A b = 0 := by
  apply average b (MonoidHom.id G) Function.surjective_id 0
  intro g h
  change g = 1 at h
  simp [h]

end CatLib.Frobenius.Boundary
