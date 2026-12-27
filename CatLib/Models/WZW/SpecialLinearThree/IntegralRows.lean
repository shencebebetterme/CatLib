/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:10:43 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearThree.Graph
public import CatLib.Models.RankFive.Tables

@[expose] public section

/-! # Computing the integral sector by the vector fusion graph

Rows are multiplicity vectors for a fixed right factor. The vector and
its dual act by the two orientations of the graph. Associativity then
computes products in the integral sector without solving for any other
Verlinde coefficients.
-/

namespace CatLib.WZW.SpecialLinearThree

open Finset

def integralIndex (a : Fin 5) : Fin 15 := a.castLE (by decide)

private def step (edges : Fin 15 → Finset (Fin 15)) (f : Fin 15 → ℕ) (i : Fin 15) : ℕ :=
  ∑ j ∈ edges i, f j

/-- Rows for weights (0,0), (1,1), (2,2), (3,0) and (0,3), obtained
by tensoring successively and removing the lower constituents. -/
private def integralRows (b : Fin 5) : Fin 5 → Fin 15 → ℕ :=
  let u : Fin 15 → ℕ := fun i => if integralIndex b = i then 1 else 0
  let v := step predecessors u
  let w := step successors u
  let y := step predecessors w - u
  let p := step predecessors v - w
  let q := step successors w - v
  let x := step predecessors p - y
  let t := step successors q - y
  let z := step predecessors (step predecessors q - w) - y - t
  ![u,y,z,x,t]

set_option maxHeartbeats 5000000 in
private theorem integralRows_eq : ∀ a b : Fin 5, ∀ c : Fin 15,
    integralRows b a c = if h : c.val < 5 then
      RankFive.table .adjointSU3Level4 a b ⟨c.val,h⟩ else 0 := by decide +kernel

section
variable {N : FusionTable 15} {d : Fin 15 → Fin 15}
    (h : N.Laws 0 d)
    (v : ∀ i j, N 5 i j = if j ∈ successors i then 1 else 0)

include h v
private theorem reverse_fusion (i j : Fin 15) :
    N 6 i j = if j ∈ predecessors i then 1 else 0 := by
  have eq : d 5 = 6 := by
    have p := h.coeff_unit 5 6
    rw [v, ite_eq_left (show 0 ∈ successors 6 by decide)] at p
    split at p <;> simp_all only [one_ne_zero]
  rw [← eq]
  have cyclic := h.coeff_cyclic (d j) (d 5) i
  rw [h.dual_involutive, ← h.dual_mul 5 j i, v] at cyclic
  simp only [← cyclic, reverse]

omit v in
private theorem step_eq {k : Fin 15} {f g : Fin 15 → Finset (Fin 15)}
    (e : ∀ i j, j ∈ f i ↔ i ∈ g j)
    (p : ∀ i j, N k i j = if j ∈ f i then 1 else 0) (i b : Fin 15) :
    step g (N i b) = ∑ j ∈ f i, N j b := by
  funext c
  have a := h.assoc k i b c
  simp only [p, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at a
  simp only [← sum_filter] at a
  rw [show univ.filter (fun j => j ∈ f i) = f i by ext; simp,
    show univ.filter (fun j => c ∈ f j) = g c by ext; simp [e]] at a
  rw [Finset.sum_apply]
  exact a.symm

set_option maxHeartbeats 1500000 in
private theorem rows_eq (b : Fin 5) : integralRows b = fun a => N (integralIndex a) (integralIndex b) := by
  let i := integralIndex b
  have f := fun j => step_eq h (fun a c => (reverse a c).symm) v j i
  have g := fun j => step_eq h (fun a c => reverse c a) (reverse_fusion h v) j i
  have u : (fun c => if integralIndex b = c then 1 else 0) = N 0 i := (funext (h.leftUnit i)).symm
  have v₁ : step predecessors (N 0 i) = N 5 i := by simpa [successors] using f 0
  have w₁ : step successors (N 0 i) = N 6 i := by simpa [predecessors] using g 0
  have y : step predecessors (N 6 i) - N 0 i = N 1 i := by
    rw [f]
    funext j
    simp [successors]
  have p : step predecessors (N 5 i) - N 6 i = N 7 i := by
    rw [f]
    funext j
    simp [successors]
  have q : step successors (N 6 i) - N 5 i = N 8 i := by
    rw [g]
    funext j
    simp [predecessors]
  have x : step predecessors (N 7 i) - N 1 i = N 3 i := by
    rw [f]
    funext j
    simp [successors]
  have t : step successors (N 8 i) - N 1 i = N 4 i := by
    rw [g]
    funext j
    simp [predecessors]
  have a : step predecessors (N 8 i) - N 6 i = N 9 i := by
    rw [f]
    funext j
    simp [successors]
  have z : step predecessors (N 9 i) - N 1 i - N 4 i = N 2 i := by
    rw [f]
    funext j
    simp [successors]
  unfold integralRows
  simp only [u, v₁, w₁, y, p, q, x, t, a, z]
  funext j
  fin_cases j <;> rfl

/-- The first five labels are fusion closed, with exactly the registered rule. -/
theorem integral_fusion_of_vector (a b : Fin 5) (c : Fin 15) :
    N (integralIndex a) (integralIndex b) c = if h : c.val < 5 then
      RankFive.table .adjointSU3Level4 a b ⟨c.val,h⟩ else 0 := by
  rw [← congrFun (congrFun (rows_eq h v b) a) c]
  exact integralRows_eq a b c

end
end CatLib.WZW.SpecialLinearThree
