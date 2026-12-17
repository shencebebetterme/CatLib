/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:01:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutSlices
public import CatLib.FusionCategory.Frobenius.ProductLift

/-! # Induction on cuts in the colored disk group

There are no auxiliary groups of marked spheres in this induction.
The unsolved geometric step concerns joint restriction to the products
given by splitting along a proper interval. The tests run through all
reorderings, including changes of which markings belong to the lists.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid Intervals Sphere BraidPadding ColoredBraid Boundary
open groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a : GroupOn n)


open Constituent

variable {r w} (A : Rep.{0} ℂ (Colored r w))

def Proper (S : Finset ℕ) (i j : ℕ) : Prop :=
  i ∈ S ∧ j ∈ S ∧ i < j ∧
    (inner S i j).card < S.card ∧ (outer S i j).card < S.card

/-- At each size, the restrictions of a global class to all the split
products detect its restrictions to the moving components of that size. -/
def BoundaryInjection : Prop :=
  ∀ s : ℕ, 5 ≤ s → s ≤ n → ∀ b : cocycles₁ A,
    (∀ (a : GroupOn n) (S : Finset ℕ) (ok : S ⊆ Finset.Icc 1 n),
      S.card = s → ∀ i j, Proper S i j → TrivialAlong b (glue r w a S i j ok)) →
    ∀ (a : GroupOn n) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → S.card = s →
      TrivialAlong b (moving r w a S).subtype

/-- Lifting fixed vectors is used on proper subgroups only. -/
def Lifting : Prop :=
  ∀ (a : GroupOn n) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → S.card < n →
    FixedLift (A.ρ.comp (moving r w a S).subtype)

variable {A}

theorem induction_on_cuts (hn : 4 ≤ n) (hr : 0 < r)
    (inj : BoundaryInjection A) (lift : Lifting A) (b : cocycles₁ A) (test : Pairs b) :
    H1π A b = 0 := by
  suffices ∀ s, ∀ a S, S ⊆ Finset.Icc 1 n → S.card = s →
      TrivialAlong b (moving r w a S).subtype from
    root_vanishing b (this _ _ _ le_rfl rfl)
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a S ok hs
    by_cases h : s ≤ 4
    · exact small a b hr hn S ok (by omega) test
    have bound : s ≤ n := by
      have le := Finset.card_le_card ok
      rw [Nat.card_Icc] at le
      omega
    refine inj s (by omega) bound b ?_ a S ok hs
    intro g U hu size i j hp
    obtain ⟨_,_,_,hi,hj⟩ := hp
    have pin := (inner_le U i j).trans hu
    have pout := (outer_le U i j).trans hu
    exact product_lift b _ _ (separated r w g U hu i j)
      (lift g _ pout (by omega))
      (ih _ (hi.trans_eq size) g _ pin rfl)
      (ih _ (hj.trans_eq size) g _ pout rfl)

theorem detect {K : Type} (τ : K ≃ I) (hn : 4 ≤ n) (hr : 0 < r)
    (inj : BoundaryInjection A) (lift : Lifting A)
    (b : cocycles₁ A) (test : AllSlices τ r b) : H1π A b = 0 :=
  induction_on_cuts hn hr inj lift b (pairs τ b test)

end CatLib.Frobenius.Disk.Cuts
