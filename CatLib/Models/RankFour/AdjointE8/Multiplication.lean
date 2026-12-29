/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:28:59 +08:00
-/
module

public import CatLib.Models.SlTwo.E8Induction
public import CatLib.Models.RankFour.Catalog

/-! # Multiplication on the four even vertices of E₈

The row for free weight six contains two simples. Subtracting the row
for weight four recovers the missing vertex. We apply this triangular
change of basis in both inputs, retaining all eight outputs so that the
multiplication computation also proves closure.
-/

@[expose] public section
namespace CatLib.RankFour.AdjointE8
open SlTwo
set_option maxRecDepth 10000
set_option maxHeartbeats 950000

/-- The even vertices, in the order of the rank-four catalogue. -/
def vertex : Fin 4 ↪ Fin 8 where
  toFun := ![0,6,4,2]
  inj' := by decide

/-- The corresponding rows of the induction matrix. -/
def freeWeight : Fin 4 → Weight 28 := ![0,6,4,2]

/-- Coefficients of the proposed even products in the full eight-point basis. -/
def expanded (l : Fin 8) (i j : Fin 4) : ℤ :=
  ∑ r : Fin 4, if vertex r = l then (Model.adjointE8.table i j r : ℤ) else 0

theorem expanded_vertex (i j r : Fin 4) :
    expanded (vertex r) i j = Model.adjointE8.table i j r := by
  simp [expanded]

theorem vertex_of_expanded {l : Fin 8} {i j : Fin 4} (h : expanded l i j ≠ 0) :
    ∃ r, vertex r = l := by
  by_contra! hn
  exact h (by simp [expanded,hn])

private def addRow (f : Fin 4 → ℤ) (i : Fin 4) : ℤ :=
  f i + if i = 1 then f 2 else 0

private theorem addRow_injective : Function.Injective addRow := by
  intro f g h
  have eq : f 2 = g 2 := by simpa [addRow] using congrFun h 2
  funext i
  simpa [addRow,eq] using congrFun h i

private theorem induction_row (i : Fin 4) (f : Fin 8 → ℤ) :
    (∑ a, e8Induction (freeWeight i) a * f a) = addRow (fun r => f (vertex r)) i := by
  have row : ∀ (i : Fin 4) a, e8Induction (freeWeight i) a =
      (if vertex i = a then 1 else 0) + if i = 1 then (if vertex 2 = a then 1 else 0) else 0 := by
    decide +kernel
  simp only [row,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib]
  by_cases hi : i = 1 <;> simp [hi,addRow]

set_option maxHeartbeats 8000000 in
private theorem certificate :
    ∀ i j l, addRow (fun a => addRow (expanded l a) j) i =
      ∑ w : Weight 28, (fusion 28 (freeWeight i) (freeWeight j) w : ℤ) * e8Induction w l := by
  decide +kernel

/-- Tensorator compatibility, restricted to the four free weights, already
forces every coefficient on the even vertices, including all odd outputs. -/
theorem products_of_induction (l : Fin 8) (N : Fin 8 → Fin 8 → ℤ)
    (h : ∀ i j, (∑ a, e8Induction (freeWeight i) a *
      ∑ b, e8Induction (freeWeight j) b * N a b) =
      ∑ w : Weight 28, (fusion 28 (freeWeight i) (freeWeight j) w : ℤ) * e8Induction w l) :
    ∀ i j, N (vertex i) (vertex j) = expanded l i j := by
  have q (j : Fin 4) :
      (fun a => addRow (fun b => N (vertex a) (vertex b)) j) =
      (fun a => addRow (expanded l a) j) := by
    apply addRow_injective
    funext i
    simpa only [induction_row] using (h i j).trans (certificate i j l).symm
  intro i j
  exact congrFun (addRow_injective (funext fun k => congrFun (q k) i)) j

theorem induction_nonneg : ∀ i w, 0 ≤ e8Induction w i := by decide +kernel

/-- Weights and vertices in the same induction channel have the same parity. -/
theorem induction_parity :
    ∀ a w, e8Induction w a ≠ 0 → w.val % 2 = a.val % 2 := by
  decide +kernel

private theorem channel_parity {x y w : Weight 28} (h : fusion 28 x y w ≠ 0) :
    (x.val + y.val) % 2 = w.val % 2 := by
  unfold fusion fusionCoeff at h
  split at h
  · rename_i ht
    rw [Nat.even_iff] at ht
    omega
  · contradiction

/-- Any nonnegative product law compatible with induction respects the
two colours of the E₈ graph. -/
theorem parity_of_induction (l : Fin 8) (N : Fin 8 → Fin 8 → ℕ)
    (h : ∀ x y, (∑ a, e8Induction x a * ∑ b, e8Induction y b * (N a b : ℤ)) =
      ∑ w : Weight 28, (fusion 28 x y w : ℤ) * e8Induction w l)
    {a b : Fin 8} (hab : N a b ≠ 0) : (a.val + b.val) % 2 = l.val % 2 := by
  have dom : ∀ i, ∃ w, 0 < e8Induction w i := by decide +kernel
  obtain ⟨x,hx⟩ := dom a
  obtain ⟨y,hy⟩ := dom b
  have nz : 0 < ∑ w : Weight 28, (fusion 28 x y w : ℤ) * e8Induction w l := by
    rw [← h]
    have inner (i j : Fin 8) : 0 ≤ e8Induction y j * (N i j : ℤ) :=
      mul_nonneg (induction_nonneg j y) (Int.natCast_nonneg _)
    refine Finset.sum_pos' ?_ ⟨a,Finset.mem_univ _,mul_pos hx ?_⟩
    · intro i _
      exact mul_nonneg (induction_nonneg i x) (Finset.sum_nonneg fun j _ => inner i j)
    exact Finset.sum_pos' (fun j _ => inner a j)
      ⟨b,Finset.mem_univ _,mul_pos hy (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hab))⟩
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz.ne'
  have ha := induction_parity a x hx.ne'
  have hb := induction_parity b y hy.ne'
  have hl := induction_parity l w (right_ne_zero_of_mul hw)
  have c : fusion 28 x y w ≠ 0 := Int.ofNat_ne_zero.mp (left_ne_zero_of_mul hw)
  rw [Nat.add_mod,← ha,← hb,← Nat.add_mod,channel_parity c,hl]

end CatLib.RankFour.AdjointE8
