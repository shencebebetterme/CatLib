/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:55:45 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Squares
public import CatLib.FusionCategory.Connection.Pentavalent

/-! # Sparse transport on the five-step paths of the H₁ graph -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Connection

namespace Cells
variable {p : Parameter} (M : Cells p)

/-- Remove the weight of the horizontal intermediate vertex. -/
def D (x i v z : Vertex) := M.S x i v z / p.d i

theorem off (x i v z : Vertex) (e : ¬ (Edge x i ∧ Edge v z)) : M.D x i v z = 0 := by
  rw [D,M.zero _ _ _ _ (fun t => e ⟨t.1,t.2.2.1⟩),zero_div]

theorem absent (x i v z : Vertex) (e : ¬ (Edge x i ∧ Edge i z)) : M.D x i v z = 0 := by
  rw [D,M.zero _ _ _ _ (fun t => e ⟨t.1,t.2.2.2⟩),zero_div]

/-- A five-step invariant normalized on the unique return path at the unit. -/
structure Flat where
  P : Vertex → Vertex → Vertex → Vertex → Vertex → ℂ
  root : P 0 1 3 3 1 = 1
  move : ∀ x v i j l r w, Edge x v → Edge x w →
    moveFive M.D P x v i j l r w = if v = w then P v i j l r else 0

def step (x v z : Vertex) (f : Vertex → ℂ) := ∑ i, M.D x i v z * f i

theorem step_eq (P : Vertex → Vertex → Vertex → Vertex → Vertex → ℂ)
    (x v i j l r w : Vertex) :
    moveFive M.D P x v i j l r w =
      M.step x v i (fun a => M.step a i j (fun b => M.step b j l (fun c =>
        M.step c l r (fun d => M.D d x r w * P x a b c d)))) := rfl

variable (v : Vertex) (f : Vertex → ℂ)

theorem step00 : M.step 0 v 0 f =
    M.D 0 1 v 0 * f 1 := by
  rw [step,Fin.sum_univ_four,M.absent 0 0 v 0 (by decide),
    M.absent 0 2 v 0 (by decide),
    M.absent 0 3 v 0 (by decide)]
  simp

theorem step03 : M.step 0 v 3 f =
    M.D 0 1 v 3 * f 1 := by
  rw [step,Fin.sum_univ_four,M.absent 0 0 v 3 (by decide),
    M.absent 0 2 v 3 (by decide),
    M.absent 0 3 v 3 (by decide)]
  simp

theorem step11 : M.step 1 v 1 f =
    M.D 1 0 v 1 * f 0 + M.D 1 3 v 1 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 1 1 v 1 (by decide),
    M.absent 1 2 v 1 (by decide)]
  simp

theorem step12 : M.step 1 v 2 f =
    M.D 1 3 v 2 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 1 0 v 2 (by decide),
    M.absent 1 1 v 2 (by decide),
    M.absent 1 2 v 2 (by decide)]
  simp

theorem step13 : M.step 1 v 3 f =
    M.D 1 3 v 3 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 1 0 v 3 (by decide),
    M.absent 1 1 v 3 (by decide),
    M.absent 1 2 v 3 (by decide)]
  simp

theorem step21 : M.step 2 v 1 f =
    M.D 2 3 v 1 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 2 0 v 1 (by decide),
    M.absent 2 1 v 1 (by decide),
    M.absent 2 2 v 1 (by decide)]
  simp

theorem step22 : M.step 2 v 2 f =
    M.D 2 2 v 2 * f 2 + M.D 2 3 v 2 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 2 0 v 2 (by decide),
    M.absent 2 1 v 2 (by decide)]
  simp

theorem step23 : M.step 2 v 3 f =
    M.D 2 2 v 3 * f 2 + M.D 2 3 v 3 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 2 0 v 3 (by decide),
    M.absent 2 1 v 3 (by decide)]
  simp

theorem step30 : M.step 3 v 0 f =
    M.D 3 1 v 0 * f 1 := by
  rw [step,Fin.sum_univ_four,M.absent 3 0 v 0 (by decide),
    M.absent 3 2 v 0 (by decide),
    M.absent 3 3 v 0 (by decide)]
  simp

theorem step31 : M.step 3 v 1 f =
    M.D 3 3 v 1 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 3 0 v 1 (by decide),
    M.absent 3 1 v 1 (by decide),
    M.absent 3 2 v 1 (by decide)]
  simp

theorem step32 : M.step 3 v 2 f =
    M.D 3 2 v 2 * f 2 + M.D 3 3 v 2 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 3 0 v 2 (by decide),
    M.absent 3 1 v 2 (by decide)]
  simp

theorem step33 : M.step 3 v 3 f =
    M.D 3 1 v 3 * f 1 + M.D 3 2 v 3 * f 2 + M.D 3 3 v 3 * f 3 := by
  rw [step,Fin.sum_univ_four,M.absent 3 0 v 3 (by decide)]
  simp

end Cells

end CatLib.RankFour.HaagerupH1
