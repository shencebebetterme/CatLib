/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:14:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityModule

/-! # A single parity corner for all simple module objects -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita LocalTrace LocalBlock
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096


namespace Exchange.Full

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V J K : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    [Simple J] [Simple K] (hj : block u v J) (hk : block u v K)

include hj in
theorem opposite_entire {Z : A} (h : block v u Z) :
    rightOrbit (Jᘁ : A) (block u u) Z := by
  let e := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) Z).some
  exact (rightOrbit (Jᘁ : A) (block u u)).prop_of_retract (Retract.ofIso e)
    ((data hj).dualM (entire hj ⟨dual_row u h.2,LocalBlock.dual_column v h.1⟩))

theorem uniform : (data hj).cut = (data hk).cut := by
  unfold OrbitData.cut
  congr 1
  funext g t
  apply propext
  cases g
  · exact and_congr Iff.rfl ⟨fun h => other hk ((data hj).supF _ h),
      fun h => other hj ((data hk).supF _ h)⟩
  · exact and_congr ⟨fun h => entire hk ((data hj).supM _ h),
      fun h => entire hj ((data hk).supM _ h)⟩
      ⟨fun h => opposite_entire hk ((data hj).supN _ h),
        fun h => opposite_entire hj ((data hk).supN _ h)⟩

/-- This predicate packages both odd dimension identities, so transport
to a single common cut does not require comparing choices of duals. -/
def realizes {D : Cut ℂ A} (d : Admissible D) (z : ℂ) (r : ℝ) : Prop :=
  ∃ (Y : d.Total) (_ : Simple Y) (b : Y ≅ (doubleDual d.Total).obj Y),
    d.grading.degree (SimpleClass.of Y) = -1 ∧ squaredNormOfIso ℂ b = z ^ 2 ∧
    fusionFPDim ℂ Y = r

attribute [local instance] OrbitData.simple_odd

theorem realizes_all (s : K ≅ (doubleDual A).obj K) :
    realizes (data hj).admissible (blockNormOfIso ℂ u v s) (fusionFPDim ℂ (blockEnd hk)) := by
  have changeCut {D D' : Cut ℂ A} (a : Admissible D) (a' : Admissible D') (e : D = D')
      (z : ℂ) (r : ℝ) : realizes a z r ↔ realizes a' z r := by subst D'; rfl
  rw [changeCut _ (data hk).admissible (uniform hj hk)]
  let d := data hk
  let Y := d.admissible.incl.obj d.odd
  let t := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) Y).some
  exact ⟨Y,inferInstance,t,d.odd_degree,d.odd_norm s t,odd_fp hk⟩

end Exchange.Full
end CatLib.Frobenius
