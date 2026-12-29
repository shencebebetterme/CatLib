/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:03:08 +08:00
-/
module

public import CatLib.TensorCategory.Extension.LiftIsomorphism
public import CatLib.TensorCategory.Extension.ConjugatePair

/-! # Coherence of braided actions by averaging

Multiplying over the last argument gives explicit corrections of both
the associativity defect and the intertwiner defect. This works also
when the acting group and the tensor automorphisms of the identity
live in different universes. More generally one can contract the same
cochains with an inverse pair of elements preserved by conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {G : Type*} [Group G] [Fintype G]

section Averaging
variable {A : Type*} [CommGroup A] {ρ : G →* MulAut A}

theorem IsTwistedTwoCocycle.gauge_of_card_pow {j : G → G → A}
    (hj : IsTwistedTwoCocycle ρ j) (h : ∃ n : ℕ, ∀ a : A, (a ^ Fintype.card G) ^ n = a) :
    ∃ s : G → A, ∀ a b, j a b * s (a*b) = ρ a (s b) * s a := by
  obtain ⟨n,h⟩ := h
  refine ⟨fun a => (∏ c, j a c)^n,fun a b => ?_⟩
  have e := Finset.prod_congr (s₁ := Finset.univ) rfl (fun c _ => hj a b c)
  have shift : (∏ c, j a (b*c)) = ∏ c, j a c := Equiv.prod_comp (Equiv.mulLeft b) (j a)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    ← map_prod,shift,mul_comm] at e
  have t := congrArg (· ^ n) e
  rw [mul_pow,mul_pow,← map_pow,h] at t
  exact t

theorem IsTwistedThreeCocycle.gauge_of_card_pow {ω : G → G → G → A}
    (ho : IsTwistedThreeCocycle ρ ω) (h : ∃ n : ℕ, ∀ a : A, (a ^ Fintype.card G) ^ n = a) :
    ∃ j : G → G → A, ∀ a b c, ω a b c * j (a*b) c * j a b = ρ a (j b c) * j a (b*c) := by
  obtain ⟨n,h⟩ := h
  refine ⟨fun a b => ((∏ d, ω a b d)^n)⁻¹,fun a b c => ?_⟩
  have e := Finset.prod_congr (s₁ := Finset.univ) rfl (fun d _ => ho a b c d)
  have shift : (∏ d, ω a b (c*d)) = ∏ d, ω a b d := Equiv.prod_comp (Equiv.mulLeft c) (ω a b)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,← map_prod,shift] at e
  have t := congrArg (· ^ n) e
  simp only [mul_pow,← map_pow,h] at t
  rw [mul_assoc,← mul_inv,t,map_inv,mul_inv,mul_inv]
  simp only [← mul_assoc,mul_inv_cancel,one_mul]
  exact mul_comm _ _

theorem IsTwistedTwoCocycle.gauge_of_averaging {j : G → G → A}
    (hj : IsTwistedTwoCocycle ρ j) (h : TwistedAveraging ρ) :
    ∃ s : G → A, ∀ a b, j a b * s (a*b) = ρ a (s b) * s a := by
  cases h with
  | power p => exact hj.gauge_of_card_pow p
  | pair t stable sum => exact TwistedAveraging.gauge₂ t stable sum hj

theorem IsTwistedThreeCocycle.gauge_of_averaging {ω : G → G → G → A}
    (ho : IsTwistedThreeCocycle ρ ω) (h : TwistedAveraging ρ) :
    ∃ j : G → G → A, ∀ a b c, ω a b c * j (a*b) c * j a b = ρ a (j b c) * j a (b*c) := by
  cases h with
  | power p => exact ho.gauge_of_card_pow p
  | pair t stable sum => exact TwistedAveraging.gauge₃ t stable sum ho

end Averaging

namespace BraidedAutEquivClass
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C]
    (ρ : G →* BraidedAutEquivClass k C)
    (h : ∃ n : ℕ, ∀ s : TensorIdentityAut C, (s ^ Fintype.card G) ^ n = s)

theorem lift_of_averaging (av : TwistedAveraging (coefficients ρ)) : Nonempty (Lift ρ) := by
  let m := (representatives ρ).comparisons
  obtain ⟨j,hj⟩ := m.defect_cocycle.gauge_of_averaging av
  refine ⟨Representatives.Comparisons.Associative.lift (m := m.twist j)
    ((m.twist j).associative_iff.mpr fun a b c => ?_)⟩
  have e := (m.related_twist j).defect_change a b c
  rw [hj] at e
  exact mul_right_cancel ((mul_right_cancel e.symm).trans (one_mul _).symm)

include h in
theorem lift_of_card_pow : Nonempty (Lift ρ) := lift_of_averaging _ (.power h)

variable {ρ}

theorem Lift.isomorphic_of_averaging (av : TwistedAveraging (coefficients ρ))
    (L M : Lift ρ) : L.Isomorphic M := by
  let m := L.comparisons
  let u := L.representatives.change M.representatives
  let p := u.pull M.comparisons
  have hp : p.Associative := by
    apply p.associative_iff.mpr
    intro a b c
    rw [show p = u.pull M.comparisons from rfl,u.pull_defect]
    exact M.comparisons.associative_iff.mp M.associative a b c
  obtain ⟨s,hs⟩ := (L.associative.ratio_cocycle hp).gauge_of_averaging av
  have unit : m.ratio m = 1 :=
    (m.related_ratio m).unique (by intro a b X; simp)
  have t := (Representatives.Comparisons.isomorphic_iff m hp L.associative).mpr
    ⟨s,fun a b => by rw [unit]; exact (hs a b).trans (one_mul _).symm⟩
  obtain ⟨v,sq,_⟩ := t
  have r : v.Square p m := sq
  exact ⟨_,r.symm.trans (u.square_pull _)⟩

include h in
theorem Lift.isomorphic_of_card_pow (L M : Lift ρ) : L.Isomorphic M :=
  Lift.isomorphic_of_averaging (.power h) L M

end BraidedAutEquivClass
end CatLib
