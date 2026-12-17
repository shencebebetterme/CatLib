/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.MoritaClasses
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Existence
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Twist

/-! # The five module classes of rank at least ten

The path data of §9 suffice for the full count in this range.
The resulting tensor classes are invariant under endpoint reversal.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules
open CategoryTheory Actions SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)

theorem count_large_of_ten (a : Model.r10.HasLift H.e) (r : Model) (large : 10 ≤ r.rank) :
    Nat.card (H.Fiber r) = 1 := by
  obtain ⟨i,j,k⟩ := Model.lifts_of_ten H.e H.unit H.sd H.fusion a
  by_cases reg : r = .r24
  · subst r
    exact H.count_regular
  have size : r.rank = 10 ∨ r.rank = 12 ∨ r.rank = 16 := by
    revert reg large
    cases r <;> decide
  apply H.count_of_algebra r size
  rw [← H.fiber_algebra_iff, H.nonempty_fiber_iff]
  cases r <;> first | assumption | contradiction

variable {V : RankTen.Vertices (H.e 18).rep (H.e 21).rep} (D : V.Cells)
include D

/-- The binary vertices and path coordinates give one class for each
of the five rows of rank at least ten. -/
theorem count_large (r : Model) (large : 10 ≤ r.rank) : Nat.card (H.Fiber r) = 1 :=
  H.count_large_of_ten (RankTen.theorem9_1_exists H.e H.unit H.fusion D) r large

/-- Only five terms now remain to be counted. -/
theorem count_small :
    Nat.card (ModuleClass C) =
      Nat.card (H.Fiber .r2) + Nat.card (H.Fiber .r4) + Nat.card (H.Fiber .r6) +
      Nat.card (H.Fiber .r8) + Nat.card (H.Fiber .r8') + 5 := by
  rw [H.count_modules, H.count_large D .r10 (by decide), H.count_large D .r12 (by decide),
    H.count_large D .r16 (by decide), H.count_large D .r16' (by decide)]

variable (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    (swap : H.Reverses F)
include swap

theorem count_small_of_exchange :
    Nat.card (ModuleClass C) =
      Nat.card (H.Fiber .r2) + Nat.card (H.Fiber .r4) + Nat.card (H.Fiber .r6) +
      2 * Nat.card (H.Fiber .r8) + 5 := by
  rw [H.count_small D, show Nat.card (H.Fiber .r8') = Nat.card (H.Fiber .r8) from
    H.card_flip F swap .r8']
  omega

omit D in
/-- The two rank-sixteen actions have tensor equivalent duals.
This uses only the reversing autoequivalence and the marked rules. -/
theorem dual_sixteen (x : H.Fiber .r16) (y : H.Fiber .r16') :
    dualClass ℂ C x.val = dualClass ℂ C y.val := by
  let := H.unique_sixteen Model.r16.flip rfl
  have h : H.exchangeFiber F swap .r16 x = y := Subsingleton.elim _ _
  rw [← h]
  exact (dualClass_restrict ℂ C F x.val).symm

end CatLib.MoritaClassification.HeckeRules
