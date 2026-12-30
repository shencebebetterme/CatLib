/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:23:10 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Legal
public import CatLib.FusionCategory.FusionMultiplicity.SingleVertex

/-! # Vertex equations supported on the exceptional trivalent space -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

structure SingleBlock (u : Gauge) (A : Matrix (Fin 6) (Fin 6) ℂ) : Prop where
  exceptional : vertex u 3 3 3 = A
  trivial : ∀ a b c, ¬ (a = 3 ∧ b = 3 ∧ c = 3) → vertex u a b c = 1

theorem gauge_of_block (A : Matrix (Fin 6) (Fin 6) ℂ) (inv : A * Aᵀ = 1) :
    ∃ u, SingleBlock u A := by
  let p : (rules .six).GaugeVertex := ⟨(3,3,3),by decide⟩
  let B : (Matrix (Fin 6) (Fin 6) ℂ)ˣ := ⟨A,Aᵀ,inv,mul_eq_one_comm.mp inv⟩
  let full : ∀ i, (rules .six).allows p.val.1 p.val.2.1 p.val.2.2 i := by decide
  refine ⟨(rules .six).singleVertexGauge p full B,?_,?_⟩
  · unfold vertex
    rw [singleVertex_action,ite_eq_left rfl]
  · intro a b c h
    have e : (a,b,c) ≠ p.val := by simpa [p] using h
    unfold vertex
    rw [singleVertex_action,ite_eq_right e]

namespace SingleBlock
variable {u : Gauge} {A : Matrix (Fin 6) (Fin 6) ℂ} (s : SingleBlock u A)
include s

theorem gXX {g : Label} (h : g ≠ 3) (i j : Fin 6) :
    Equation u g 3 3 3 3 3 0 i j 0 ↔
      ∑ a, A i a * entry g 3 3 3 3 3 0 a j 0 =
      ∑ a, entry g 3 3 3 3 3 0 i a 0 * A a j := by
  simp [Equation,s.exceptional,s.trivial g 3 3 (by simp [h]),Matrix.one_apply]

theorem XgX {g : Label} (h : g ≠ 3) (i j : Fin 6) :
    Equation u 3 g 3 3 3 3 0 i 0 j ↔
      ∑ a, A i a * entry 3 g 3 3 3 3 0 a 0 j =
      ∑ a, entry 3 g 3 3 3 3 0 i 0 a * A a j := by
  simp [Equation,s.exceptional,s.trivial g 3 3 (by simp [h]),
    s.trivial 3 g 3 (by simp [h]),Matrix.one_apply]

theorem XXg {g : Label} (h : g ≠ 3) (i j : Fin 6) :
    Equation u 3 3 g 3 3 3 i 0 0 j ↔
      ∑ a, A i a * entry 3 3 g 3 3 3 a 0 0 j =
      ∑ a, entry 3 3 g 3 3 3 i 0 0 a * A a j := by
  simp [Equation,s.exceptional,s.trivial 3 g 3 (by simp [h]),Matrix.one_apply]

theorem XXXg {g : Label} (h : g ≠ 3) (i j : Fin 6) :
    Equation u 3 3 3 g 3 3 i 0 j 0 ↔
      ∑ a, A i a * entry 3 3 3 g 3 3 a 0 j 0 =
      ∑ a, entry 3 3 3 g 3 3 i 0 a 0 * A a j := by
  simp [Equation,s.exceptional,s.trivial 3 3 g (by simp [h]),Matrix.one_apply]

theorem xX {x : Label} (h : x ≠ 3) (k l : Fin 6) :
    Equation u 3 3 3 3 x 3 0 0 k l ↔ entry 3 3 3 3 x 3 0 0 k l =
      ∑ a, ∑ b, entry 3 3 3 3 x 3 0 0 a b * (A a k * A b l) := by
  simp [Equation,s.exceptional,s.trivial 3 3 x (by simp [h]),
    s.trivial x 3 3 (by simp [h]),Matrix.one_apply]

theorem Xy {y : Label} (h : y ≠ 3) (i j : Fin 6) :
    Equation u 3 3 3 3 3 y i j 0 0 ↔
      ∑ a, ∑ b, A i a * A j b * entry 3 3 3 3 3 y a b 0 0 =
      entry 3 3 3 3 3 y i j 0 0 := by
  simp [Equation,s.exceptional,s.trivial 3 3 y (by simp [h]),
    s.trivial 3 y 3 (by simp [h]),Matrix.one_apply]

theorem core (i j k l : Fin 6) :
    Equation u 3 3 3 3 3 3 i j k l ↔
      ∑ a, ∑ b, A i a * A j b * entry 3 3 3 3 3 3 a b k l =
      ∑ a, ∑ b, entry 3 3 3 3 3 3 i j a b * (A a k * A b l) := by
  simp [Equation,s.exceptional]

end SingleBlock

end CatLib.IzumiXu.Action
