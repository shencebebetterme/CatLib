/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ModuleClasses
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankTen.MixedGram
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Sixteen

/-! # Counting module categories over a marked Hecke category

The ten terms below count equivalence classes. In particular, the two
rank-sixteen terms come from distinct labeled actions, whereas rank two
has a single labeled action and can have more than one lift.
-/

@[expose] public section
noncomputable section

namespace CatLib.MoritaClassification
open CategoryTheory Actions
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u

/-- Order of the labeled rows, including both endpoint choices. -/
def rowOrder : Fin 10 ≃ Model where
  toFun := ![.r2, .r4, .r6, .r8, .r8', .r10, .r12, .r16, .r16', .r24]
  invFun
    | .r2 => 0
    | .r4 => 1
    | .r6 => 2
    | .r8 => 3
    | .r8' => 4
    | .r10 => 5
    | .r12 => 6
    | .r16 => 7
    | .r16' => 8
    | .r24 => 9
  left_inv := by decide
  right_inv := by intro r; cases r <;> rfl

theorem Actions.Model.forcesRoot_ten : Model.r10.ForcesRoot :=
  fun _ _ F => Actions.RankTen.root_column F

variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
namespace HeckeRules
variable (H : HeckeRules C)

theorem algebra_iso_ten (A B : Mon C) (sa : IsSeparableAlgebraObject A.X)
    (sb : IsSeparableAlgebraObject B.X)
    (oa : GoldenRatio.HasMultiplicities H.e Model.r10.profile A.X)
    (ob : GoldenRatio.HasMultiplicities H.e Model.r10.profile B.X) : Nonempty (A ≅ B) :=
  Model.r10.algebra_iso_of_gram H.e H.unit H.sd H.fusion A B sa sb oa ob Model.forcesRoot_ten

/-- A test on nonnegative integral matrices implies uniqueness on the quotient. -/
theorem unique_of_gram (r : Model) (force : r.ForcesRoot) : Subsingleton (H.Fiber r) := by
  apply H.subsingleton_fiber
  rintro M N ⟨f,hf⟩ ⟨g,hg⟩
  let := finite_model M
  let := finite_model N
  let := SimpleClass.fintype ℂ M.carrier
  let := SimpleClass.fintype ℂ N.carrier
  exact r.unique_of_gram H.e H.unit H.sd H.fusion M.semisimple N.semisimple
    M.indecomposable N.indecomposable f hf g hg force

theorem unique_ten : Subsingleton (H.Fiber .r10) :=
  H.unique_of_gram .r10 Model.forcesRoot_ten

theorem unique_sixteen (r : Model) (rank : r.rank = 16) : Subsingleton (H.Fiber r) :=
  H.unique_of_gram r (r.forcesRoot_sixteen rank)

/-- For four labeled rows it suffices to construct the algebra.
No uniqueness of the multiplication needs to be assumed. -/
theorem count_of_algebra (r : Model) (rank : r.rank = 10 ∨ r.rank = 12 ∨ r.rank = 16)
    (a : GoldenRatio.HasAlgebra H.e r.profile) : Nat.card (H.Fiber r) = 1 := by
  have unique : Subsingleton (H.Fiber r) := by
    rcases rank with small | mid | large
    · have : r = .r10 := by cases r <;> first | rfl | contradiction
      exact this.symm ▸ H.unique_ten
    · have : r = .r12 := by cases r <;> first | rfl | contradiction
      exact this.symm ▸ H.unique_twelve
    · exact H.unique_sixteen _ large
  exact Nat.card_eq_one_iff_unique.mpr ⟨unique, (H.fiber_algebra_iff _).mpr a⟩

/-- The ten summands are fibers of `actionRow`. The regular one contributes
exactly one, independently of existence for all the other rows. -/
theorem count_modules :
    Nat.card (ModuleClass C) =
      Nat.card (H.Fiber .r2) + Nat.card (H.Fiber .r4) + Nat.card (H.Fiber .r6) +
      Nat.card (H.Fiber .r8) + Nat.card (H.Fiber .r8') + Nat.card (H.Fiber .r10) +
      Nat.card (H.Fiber .r12) + Nat.card (H.Fiber .r16) + Nat.card (H.Fiber .r16') + 1 := by
  let : Finite (ModuleClass C) := SemisimpleModuleModel.finite_classes ℂ C
  let := Fintype.ofEquiv _ rowOrder
  have sum : Nat.card (ModuleClass C) = ∑ i, Nat.card (H.Fiber (rowOrder i)) := by
    rw [rowOrder.sum_comp (fun r => Nat.card (H.Fiber r)),
      ← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv H.actionRow).symm
  rw [sum, ← H.count_regular]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  simp only [add_assoc]
  rfl

end HeckeRules
end CatLib.MoritaClassification
