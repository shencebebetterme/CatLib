/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:07:25 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Seventh
public import CatLib.Models.RankFive.Verification
public import CatLib.FusionRing.Table.CodegreeMatrix
public import CatLib.FusionRing.Table.PositiveCharacter
import Mathlib.Tactic.LinearCombination

/-! # Recovery of the entire adjoint A₂ table from its dimensions

The four different Perron values distinguish every label except one
pair. Comparing coefficients in the integral basis first determines
each product up to the vacuum coefficient and the split between the
two labels in the pair. Cyclic reciprocity precludes a self-dual
pair and then resolves every split.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CyclicCubic
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

/-- The labels in the order used in the rank-five model registry. -/
def dimensions (w : ℝ) : Fin 5 → ℝ := ![1,w^2-1,w^2-w,w,w]

local notation "T" => table Model.adjointSU3Level4
local notation "δ" => dual Model.adjointSU3Level4

/-- The dimension vector of the registered model is characterized by
the real root of its cubic which lies above two. -/
theorem model_dimensions {w : ℝ} (top : 2 < w) (cubic : w^3-2*w^2-w+1 = 0) :
    (T).DimensionCharacter (dimensions w) := by
  constructor
  · intro i
    fin_cases i <;> simp [dimensions] <;> nlinarith [le_abs_self w]
  intro i j
  let a : Fin 5 → ℝ := ![0,1,1,0,0]
  let b : Fin 5 → ℝ := ![0,1,0,1,1]
  have p := congrArg (fun z => (a i * a j * w + (a i * b j + a j * b i)) * z) cubic
  fin_cases i <;> fin_cases j <;>
    norm_num [a,b,dimensions,Fin.sum_univ_five,table,entries,-mul_eq_zero] at p ⊢ <;>
    first | ring1 | linear_combination p

namespace Seventh
variable {O : CyclicCubic.Order} (A : Seventh O) {N : FusionTable 5} {d : Fin 5 → Fin 5}
    (h : N.Laws 0 d) (dim : N.fpDim = dimensions (A.root 0))

include A h dim

private theorem columns (i j : Fin 5) :
    N i j 0 + T i j 1 = T i j 0 + N i j 1 ∧
    N i j 1 + N i j 2 = T i j 1 + T i j 2 ∧
    N i j 3 + N i j 4 + T i j 2 = T i j 3 + T i j 4 + N i j 2 := by
  have u := h.fpDim_dimensionCharacter.map_mul i j
  rw [dim,(model_dimensions A.top (A.cubic 0)).map_mul] at u
  rw [Fin.sum_univ_five,Fin.sum_univ_five] at u
  simp [dimensions] at u
  obtain ⟨e,f,g⟩ := A.independent
    ((T i j 0:ℤ) - T i j 1 - N i j 0 + N i j 1)
    ((T i j 3:ℤ) + T i j 4 - T i j 2 - N i j 3 - N i j 4 + N i j 2)
    ((T i j 1:ℤ) + T i j 2 - N i j 1 - N i j 2) (by
      push_cast
      linear_combination u)
  omega

omit A h dim in
private theorem same {w : ℝ} (large : 2 < w) (i j : Fin 5)
    (eq : dimensions w j = dimensions w i) :
    j = i ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> simp [dimensions] at eq ⊢ <;> nlinarith [le_abs_self w]

private theorem dual_equal : d = δ := by
  have e (i : Fin 5) := same A.top i (d i) (by rw [← dim,h.fpDim_dual])
  have z : d 0 = 0 := by simpa using e 0
  have o : d 1 = 1 := by simpa using e 1
  have t : d 2 = 2 := by simpa using e 2
  have v : d 3 = 4 := by
    have q : d 3 = 3 ∨ d 3 = 4 := by simpa using e 3
    rcases q with u|u
    · have p : d 4 = 4 := by
        have a : d 4 = 4 ∨ d 4 = 3 := by simpa using e 4
        exact a.resolve_right fun b => by
          have w := h.dual_involutive 4
          rw [b,u] at w
          contradiction
      have a := A.columns h dim 3 3
      have b := A.columns h dim 4 4
      have c := A.columns h dim 3 4
      norm_num [table,entries,h.coeff_unit,u,p] at a b c
      have f := h.reciprocity 3 4 3
      have g := h.coeff_cyclic 3 4 4
      rw [u] at f
      rw [p,u] at g
      omega
    exact u
  have r : d 4 = 3 := by
    have w := h.dual_involutive 3
    rwa [v] at w
  funext i
  fin_cases i
  · exact z
  · exact o
  · exact t
  · exact v
  · exact r

/-- The assigned dimensions determine every structure constant, including
the non-self-dual pair. Commutativity or a braiding need not be assumed. -/
theorem table_eq : N = T := by
  have e := A.dual_equal h dim
  subst d
  have u := table_laws Model.adjointSU3Level4
  have block (i j : Fin 5) :
      N i j 0 = T i j 0 ∧ N i j 1 = T i j 1 ∧ N i j 2 = T i j 2 ∧
        N i j 3 + N i j 4 = T i j 3 + T i j 4 := by
    have w := A.columns h dim i j
    have eq : N i j 0 = T i j 0 := (h.coeff_unit i j).trans (u.coeff_unit i j).symm
    omega
  have head (i j k : Fin 5) (hk : k < 3) : N i j k = T i j k := by
    obtain ⟨a,b,c,_⟩ := block i j
    fin_cases k <;> first | exact a | exact b | exact c | contradiction
  have second (i j k : Fin 5) (hj : j < 3) : N i j k = T i j k := by
    rw [h.reciprocity,u.reciprocity]
    exact head _ _ _ hj
  funext i j k
  by_cases y : j < 3
  · exact second _ _ _ y
  by_cases x : i < 3
  · rw [h.dual_mul,u.dual_mul]
    exact second _ _ _ (by fin_cases i <;> first | decide | contradiction)
  by_cases z : k < 3
  · exact head _ _ _ z
  have a := (block 3 3).2.2.2
  have b := (block 3 4).2.2.2
  have c := (block 4 3).2.2.2
  have f := (block 4 4).2.2.2
  have t : N 3 3 3 = N 4 3 3 := h.reciprocity 3 3 3
  have r : N 4 4 4 = N 3 4 4 := h.reciprocity 4 4 4
  norm_num [table,entries] at a b c f
  have ix : i = 3 ∨ i = 4 := by omega
  have jx : j = 3 ∨ j = 4 := by omega
  have kx : k = 3 ∨ k = 4 := by omega
  rcases ix with rfl|rfl <;> rcases jx with rfl|rfl <;> rcases kx with rfl|rfl <;>
    norm_num [table,entries] <;> omega

end Seventh
end CatLib.RankFive.Cubic
