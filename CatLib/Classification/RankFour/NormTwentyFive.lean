/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:23:19 +08:00
-/
module

public import CatLib.Models.RankFour.Membership
public import CatLib.Classification.RankFour.NormalForm

/-! # The unique rank-four fusion table of squared norm twenty-five -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private instance (a b c d e f g h i j : ℤ) : Decidable (SelfDualEquations a b c d e f g h i j) := by
  unfold SelfDualEquations
  infer_instance

private instance (a b c d e f : ℤ) : Decidable (DualPairEquations a b c d e f) := by
  unfold DualPairEquations
  infer_instance

set_option maxHeartbeats 0 in
private theorem finite_self :
    ∀ a g j : Fin 4, (a.val^2+g.val^2+j.val^2)%3 = 0 →
    ∀ b c d e f h i : Fin 2,
      a.val^2+g.val^2+j.val^2+3*(b.val^2+c.val^2+d.val^2+f.val^2+h.val^2+i.val^2)+6*e.val^2 = 15 →
      SelfDualEquations a b c d e f g h i j →
      Model.fibonacciSquared.table.Isomorphic
        (selfDualTable a.val b.val c.val d.val e.val f.val g.val h.val i.val j.val) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem finite_pair :
    ∀ a : Fin 4, ∀ b : Fin 2, ∀ c d : Fin 3, ∀ e : Fin 2, ∀ f : Fin 3,
      a.val^2+6*b.val^2+6*c.val^2+6*d.val^2+6*e.val^2+2*f.val^2 = 15 →
      ¬ DualPairEquations a b c d e f := by
  decide +kernel

theorem norm_twenty_five {t : FusionTable 4} (form : InSelfDualCensus t ∨ InDualPairCensus t)
    (norm : t.normSq = 25) : Model.fibonacciSquared.table.Isomorphic t := by
  rcases form with ⟨a,b,c,d,e,f,g,h,i,j,rfl,eq⟩ | ⟨a,b,c,d,e,f,rfl,eq⟩
  · have n : a^2+g^2+j^2+3*(b^2+c^2+d^2+f^2+h^2+i^2)+6*e^2 = 15 := by
      simp [FusionTable.normSq,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] at norm
      omega
    have x : 1 ≤ b^2+d^2+e^2 := by
      have v := eq.1
      have w : (1:ℤ) ≤ (b:ℤ)^2+d^2+e^2 := by nlinarith
      exact_mod_cast w
    have y : 1 ≤ c^2+f^2+e^2 := by
      have v := eq.2.2.2.1
      have w : (1:ℤ) ≤ (c:ℤ)^2+f^2+e^2 := by nlinarith
      exact_mod_cast w
    have z : 1 ≤ h^2+i^2+e^2 := by
      have v := eq.2.2.2.2.2
      have w : (1:ℤ) ≤ (h:ℤ)^2+i^2+e^2 := by nlinarith
      exact_mod_cast w
    have small (k : ℕ) (r : k^2 ≤ 3) : k < 2 := by nlinarith
    have big (k : ℕ) (r : k^2 ≤ 15) : k < 4 := by nlinarith
    exact finite_self ⟨a,big a (by omega)⟩ ⟨g,big g (by omega)⟩ ⟨j,big j (by omega)⟩
      (by dsimp;omega) ⟨b,small b (by omega)⟩ ⟨c,small c (by omega)⟩ ⟨d,small d (by omega)⟩
      ⟨e,small e (by omega)⟩ ⟨f,small f (by omega)⟩ ⟨h,small h (by omega)⟩
      ⟨i,small i (by omega)⟩ n eq
  · have n : a^2+6*b^2+6*c^2+6*d^2+6*e^2+2*f^2 = 15 := by
      simp [FusionTable.normSq,dualPairTable,Fin.sum_univ_four,Matrix.cons_val] at norm
      omega
    exact (finite_pair ⟨a,by nlinarith⟩ ⟨b,by nlinarith⟩ ⟨c,by nlinarith⟩
      ⟨d,by nlinarith⟩ ⟨e,by nlinarith⟩ ⟨f,by nlinarith⟩ n eq).elim

end CatLib.RankFour
