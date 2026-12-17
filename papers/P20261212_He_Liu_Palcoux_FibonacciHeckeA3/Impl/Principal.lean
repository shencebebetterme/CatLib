/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Recognition

/-! # The principal graph and the odd module

The even vertices are numbered 0 through 6, with the root at 0.
Column j stands for odd vertex 21+j of the vertical graph in
connection57.json of Palcoux, §7. We use the Morita dual of the
odd category as the dual even part.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def graph : Matrix (Fin 7) (Fin 7) ℕ :=
  !![1,0,0,0,0,0,0;
     0,1,1,0,1,1,1;
     1,1,0,0,0,0,0;
     0,0,1,0,0,0,0;
     0,0,0,0,1,1,0;
     0,0,1,1,0,0,0;
     0,0,0,0,1,0,0]

structure Principal (A : FusionModel.{0,0,0} ℂ) where
  e : Fin 7 ≃ SimpleClass A.carrier
  unit : e 0 = fusionUnitClass ℂ
  odd : SemisimpleModuleModel.{0} ℂ A.carrier
  y : Fin 7 ≃ SimpleClass odd.carrier
  incidence : ∀ i j, Module.finrank ℂ ((y j).rep ⟶ (e i).rep ⊙ₗ (y 0).rep) = graph i j

namespace Principal

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)

include P in
theorem rank : Nat.card (SimpleClass A.carrier) = 7 :=
  (Nat.card_congr P.e.symm).trans (Nat.card_fin 7)

theorem odd_rank : Nat.card (SimpleClass P.odd.carrier) = 7 :=
  (Nat.card_congr P.y.symm).trans (Nat.card_fin 7)

theorem dual_seven (p : HeckeCenter A.carrier) (h : NoncommutativeSeven A.carrier) :
    NoncommutativeSeven P.odd.partner.carrier := by
  let q := p.along P.odd.comparison (HeckeCenter.exactAction P.odd)
  have r : exceptionalRank q.m = 7 :=
    (p.exceptional_along P.odd.comparison (HeckeCenter.exactAction P.odd)
      (p.exceptional_iff.mp h)).trans P.odd_rank
  apply q.exceptional_iff.mpr
  have main : ∀ v, IsFixed v → exceptionalRank v = 7 → v = candidate 2 1 := by
    intro v f d
    obtain ⟨i,rfl⟩ := isFixed_iff.mp f
    rw [(rank_table i).2.2] at d
    have only : ∀ i : Fin 9, ![7,6,5,6,5,4,4,3,2] i = 7 → i = 0 := by decide
    rw [only i d]
    rfl
  exact main q.m q.fixed r

end Principal
end CatLib.MoritaClassification
