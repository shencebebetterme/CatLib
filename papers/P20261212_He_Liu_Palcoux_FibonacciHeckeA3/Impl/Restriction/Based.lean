/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionRing.Table.Laws
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.FinCases

/-! # Identifying the exceptional based ring by linear equations

Use the cyclic coordinates `xᵢⱼₖ = [Xᵢ Xⱼ : Xₖ*]`. Up to cyclic permutation
and duality there are only fifty unknowns away from the tensor unit.
The two coordinates in the basis `1, 3φ` of the dimension character,
the regular traces on `X₃` and `X₆` and centrality of `X₆` suffice.
The ambiguity between labels 3 and 4 is resolved by one inequality.
-/

@[expose] public section
namespace CatLib.MoritaClassification.HeckeCenter.Exceptional
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
private theorem solve (x111 x112 x113 x115 x116 x122 x123 x124
   x125 x126 x133 x134 x135 x136 x143 x145
   x146 x155 x156 x166 x222 x223 x225 x226
   x233 x234 x235 x236 x243 x245 x246 x255
   x256 x266 x333 x334 x335 x336 x345 x346
   x354 x355 x356 x364 x365 x366 x555 x556
   x566 x666 : ℕ)
    (e0 : x136 = x146)
    (e1 : x236 = x246)
    (e2 : x364 = x346)
    (e3 : x365 = x356)
    (e4 : x111 + x112 + x115 = 1)
    (e5 : x112 + x122 + x125 = 0)
    (e6 : x113 + x124 + x135 = 1)
    (e7 : x113 + x123 + x145 = 1)
    (e8 : x115 + x125 + x155 = 1)
    (e9 : x116 + x126 + x156 = 4)
    (e10 : x122 + x222 + x225 = 1)
    (e11 : x123 + x223 + x235 = 1)
    (e12 : x124 + x223 + x245 = 1)
    (e13 : x125 + x225 + x255 = 1)
    (e14 : x126 + x226 + x256 = 4)
    (e15 : x133 + x233 + x335 = 1)
    (e16 : x134 + x234 + x345 = 2)
    (e17 : x135 + x235 + x355 = 2)
    (e18 : x136 + x236 + x365 = 4)
    (e19 : x143 + x243 + x354 = 2)
    (e20 : x155 + x255 + x555 = 4)
    (e21 : x156 + x256 + x556 = 8)
    (e22 : x166 + x266 + x566 = 17)
    (e25 : x113 + x223 + x334 + x334 + x355 + x366 = 6)
    (e26 : x116 + x226 + x346 + x364 + x556 + x666 = 27)
    (e27 : x113 + x113 + x115 + 4 * x116 = 4)
    (e28 : x124 + x123 + x125 + 4 * x126 = 5)
    (e29 : x134 + x133 + x135 + 4 * x136 = 5)
    (e30 : x133 + x143 + x145 + 4 * x146 = 5)
    (e31 : x136 + x146 + x156 + 4 * x166 = 20)
    (e32 : x223 + x223 + x225 + 4 * x226 = 4)
    (e33 : x234 + x233 + x235 + 4 * x236 = 5)
    (e34 : x233 + x243 + x245 + 4 * x246 = 5)
    (e35 : x236 + x246 + x256 + 4 * x266 = 20)
    (e36 : x334 + x333 + x335 + 4 * x336 = 6)
    (e37 : x334 + x334 + x345 + 4 * x346 = 5)
    (e38 : x364 + x336 + x365 + 4 * x366 = 24)
    (orient : x124 ≤ x123) :
    x111 = 1 ∧
    x112 = 0 ∧
    x113 = 0 ∧
    x115 = 0 ∧
    x116 = 1 ∧
    x122 = 0 ∧
    x123 = 1 ∧
    x124 = 0 ∧
    x125 = 0 ∧
    x126 = 1 ∧
    x133 = 0 ∧
    x134 = 0 ∧
    x135 = 1 ∧
    x136 = 1 ∧
    x143 = 1 ∧
    x145 = 0 ∧
    x146 = 1 ∧
    x155 = 1 ∧
    x156 = 2 ∧
    x166 = 4 ∧
    x222 = 1 ∧
    x223 = 0 ∧
    x225 = 0 ∧
    x226 = 1 ∧
    x233 = 0 ∧
    x234 = 1 ∧
    x235 = 0 ∧
    x236 = 1 ∧
    x243 = 0 ∧
    x245 = 1 ∧
    x246 = 1 ∧
    x255 = 1 ∧
    x256 = 2 ∧
    x266 = 4 ∧
    x333 = 1 ∧
    x334 = 0 ∧
    x335 = 1 ∧
    x336 = 1 ∧
    x345 = 1 ∧
    x346 = 1 ∧
    x354 = 1 ∧
    x355 = 1 ∧
    x356 = 2 ∧
    x364 = 1 ∧
    x365 = 2 ∧
    x366 = 5 ∧
    x555 = 2 ∧
    x556 = 4 ∧
    x566 = 9 ∧
    x666 = 19 := by
  obtain ⟨h112,h122,h125⟩ : x112 = 0 ∧ x122 = 0 ∧ x125 = 0 := by
    clear * - e5
    omega
  obtain ⟨h111,h113,h115,h116⟩ : x111 = 1 ∧ x113 = 0 ∧ x115 = 0 ∧ x116 = 1 := by
    clear * - e4 e6 e27 h112
    omega
  obtain ⟨h222,h223,h225,h226⟩ : x222 = 1 ∧ x223 = 0 ∧ x225 = 0 ∧ x226 = 1 := by
    clear * - e10 e11 e32 h122
    omega
  obtain ⟨h123,h124,h126⟩ : x123 = 1 ∧ x124 = 0 ∧ x126 = 1 := by
    clear * - e6 e7 h125 e28 orient
    omega
  obtain ⟨h135,h145,h235,h245⟩ : x135 = 1 ∧ x145 = 0 ∧ x235 = 0 ∧ x245 = 1 := by
    clear * - e6 e7 e11 e12 h113 h123 h124 h223
    omega
  obtain ⟨h155,h156,h255,h256⟩ : x155 = 1 ∧ x156 = 2 ∧ x255 = 1 ∧ x256 = 2 := by
    clear * - e8 e9 e13 e14 h115 h125 h116 h126 h225 h226
    omega
  obtain ⟨h133,h134,h136,h146,h143⟩ : x133 = 0 ∧ x134 = 0 ∧ x136 = 1 ∧ x146 = 1 ∧ x143 = 1 := by
    clear * - e0 e29 e30 e31 h156 h135 h145
    omega
  obtain ⟨h233,h234,h236,h246,h243⟩ : x233 = 0 ∧ x234 = 1 ∧ x236 = 1 ∧ x246 = 1 ∧ x243 = 0 := by
    clear * - e1 e33 e34 e35 h256 h235 h245
    omega
  obtain ⟨h166,h266,h566⟩ : x166 = 4 ∧ x266 = 4 ∧ x566 = 9 := by
    clear * - e22 e31 e35 h136 h146 h156 h236 h246 h256
    omega
  obtain ⟨h335,h345,h354,h355⟩ : x335 = 1 ∧ x345 = 1 ∧ x354 = 1 ∧ x355 = 1 := by
    clear * - e15 e16 e17 e19 h133 h233 h134 h234 h143 h243 h135 h235
    omega
  obtain ⟨h356,h365,h555,h556⟩ : x356 = 2 ∧ x365 = 2 ∧ x555 = 2 ∧ x556 = 4 := by
    clear * - e3 e18 e20 e21 h136 h236 h155 h255 h156 h256
    omega
  obtain ⟨h333,h334,h336,h346,h364,h366⟩ : x333 = 1 ∧ x334 = 0 ∧ x336 = 1 ∧ x346 = 1 ∧ x364 = 1 ∧ x366 = 5 := by
    clear * - e2 e36 e37 e38 e25 h113 h223 h355 h335 h345 h365
    omega
  have h666 : x666 = 19 := by
    clear * - e26 h116 h226 h346 h364 h556
    omega
  exact ⟨h111,h112,h113,h115,h116,h122,h123,h124,
   h125,h126,h133,h134,h135,h136,h143,h145,
   h146,h155,h156,h166,h222,h223,h225,h226,
   h233,h234,h235,h236,h243,h245,h246,h255,
   h256,h266,h333,h334,h335,h336,h345,h346,
   h354,h355,h356,h364,h365,h366,h555,h556,
   h566,h666⟩


/-- Numbering and multiplication in He, Liu and Palcoux,
[certificates/candidate.json](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/blob/06791ddc0b73d60a93c07a86489a0de0fbd4b919/certificates/candidate.json).
The theorem below identifies the table up to relabeling. -/
def based : FusionTable 7 :=
  ![![![1,0,0,0,0,0,0],
       ![0,1,0,0,0,0,0],
       ![0,0,1,0,0,0,0],
       ![0,0,0,1,0,0,0],
       ![0,0,0,0,1,0,0],
       ![0,0,0,0,0,1,0],
       ![0,0,0,0,0,0,1]],
    ![![0,1,0,0,0,0,0],
       ![1,1,0,0,0,0,1],
       ![0,0,0,0,1,0,1],
       ![0,0,0,0,0,1,1],
       ![0,0,1,0,1,0,1],
       ![0,0,0,1,0,1,2],
       ![0,1,1,1,1,2,4]],
    ![![0,0,1,0,0,0,0],
       ![0,0,0,1,0,0,1],
       ![1,0,1,0,0,0,1],
       ![0,1,0,1,0,0,1],
       ![0,0,0,0,0,1,1],
       ![0,0,0,0,1,1,2],
       ![0,1,1,1,1,2,4]],
    ![![0,0,0,1,0,0,0],
       ![0,0,1,1,0,0,1],
       ![0,0,0,0,0,1,1],
       ![0,0,0,0,1,1,1],
       ![1,0,1,0,0,1,1],
       ![0,1,0,1,1,1,2],
       ![0,1,1,1,1,2,5]],
    ![![0,0,0,0,1,0,0],
       ![0,0,0,0,0,1,1],
       ![0,1,0,0,1,0,1],
       ![1,1,0,0,0,1,1],
       ![0,0,0,1,0,1,1],
       ![0,0,1,1,1,1,2],
       ![0,1,1,1,1,2,5]],
    ![![0,0,0,0,0,1,0],
       ![0,0,0,0,1,1,2],
       ![0,0,0,1,0,1,2],
       ![0,0,1,1,1,1,2],
       ![0,1,0,1,1,1,2],
       ![1,1,1,1,1,2,4],
       ![0,2,2,2,2,4,9]],
    ![![0,0,0,0,0,0,1],
       ![0,1,1,1,1,2,4],
       ![0,1,1,1,1,2,4],
       ![0,1,1,1,1,2,5],
       ![0,1,1,1,1,2,5],
       ![0,2,2,2,2,4,9],
       ![1,4,4,5,5,9,19]]]

def dual : Fin 7 → Fin 7 := ![0,1,2,4,3,5,6]

def alpha : Fin 7 → ℕ := ![1,1,1,2,2,3,8]
def beta : Fin 7 → ℕ := ![0,1,1,1,1,2,4]

def prodA (i j : Fin 7) := alpha i * alpha j + 9 * beta i * beta j
def prodB (i j : Fin 7) := alpha i * beta j + beta i * alpha j + 3 * beta i * beta j

def small (i j : Fin 7) := 2 * prodB i j + (if dual i = j then 1 else 0) - prodA i j
def large (i j : Fin 7) := prodA i j - prodB i j - (if dual i = j then 1 else 0)
def trace : Fin 7 → ℕ := ![7,7,7,6,6,13,27]

private abbrev P := Fin 7 × Fin 7 × Fin 7

private def pick (p q : P) : P :=
  if 49*p.1.val + 7*p.2.1.val + p.2.2.val ≤ 49*q.1.val + 7*q.2.1.val + q.2.2.val then p else q

private def key (i j k : Fin 7) : P :=
  pick (pick (i,j,k) (pick (j,k,i) (k,i,j)))
    (pick (dual k,dual j,dual i)
      (pick (dual j,dual i,dual k) (dual i,dual k,dual j)))

private def act (t : FusionTable 7) (p : P) := t p.1 p.2.1 (dual p.2.2)

private def norm (t : FusionTable 7) (i j k : Fin 7) :=
  act t (key i j (dual k))

private theorem normalize {t : FusionTable 7} (h : t.Laws 0 dual) : t = norm t := by
  have choose (a b : P) (u : ℕ) (x : u = act t a) (y : u = act t b) :
      u = act t (pick a b) := by unfold pick; split <;> assumption
  have tri (i j k : Fin 7) :
      t i j (dual k) = act t (pick (i,j,k) (pick (j,k,i) (k,i,j))) :=
    choose _ _ _ rfl (choose _ _ _ (h.coeff_cyclic i j k)
      ((h.coeff_cyclic i j k).trans (h.coeff_cyclic j k i)))
  have step (i j k : Fin 7) : t i j (dual k) = act t (key i j k) := by
    refine choose _ _ _ (tri i j k) (Eq.trans ?_ (tri (dual k) (dual j) (dual i)))
    exact (h.dual_mul i j (dual k)).trans (h.coeff_cyclic (dual k) (dual j) (dual i)).symm
  funext i j k
  unfold norm
  exact (congrArg (t i j) (h.dual_involutive k).symm).trans (step i j (dual k))

private def reps : List P :=
  [(1,1,1),(1,1,2),(1,1,3),(1,1,5),(1,1,6),(1,2,2),(1,2,3),
   (1,2,4),(1,2,5),(1,2,6),(1,3,3),(1,3,4),(1,3,5),(1,3,6),
   (1,4,3),(1,4,5),(1,4,6),(1,5,5),(1,5,6),(1,6,6),(2,2,2),
   (2,2,3),(2,2,5),(2,2,6),(2,3,3),(2,3,4),(2,3,5),(2,3,6),
   (2,4,3),(2,4,5),(2,4,6),(2,5,5),(2,5,6),(2,6,6),(3,3,3),
   (3,3,4),(3,3,5),(3,3,6),(3,4,5),(3,4,6),(3,5,4),(3,5,5),
   (3,5,6),(3,6,4),(3,6,5),(3,6,6),(5,5,5),(5,5,6),(5,6,6),
   (6,6,6)]

private theorem cover : ∀ i j k, i ≠ 0 → j ≠ 0 → k ≠ 0 → key i j (dual k) ∈ reps := by
  intro i
  fin_cases i <;> decide +kernel

private theorem based_norm : based = norm based := by
  funext i j k
  revert j k
  fin_cases i <;> decide +kernel

/-- Uniqueness under the elementary dimension, duality and trace constraints. -/
theorem identify {t : FusionTable 7} (h : t.Laws 0 dual)
    (μ : ∀ i j, i ≠ 0 → j ≠ 0 → t i j 1 + t i j 2 + t i j 5 = small i j)
    (ν : ∀ i j, i ≠ 0 → j ≠ 0 → t i j 3 + t i j 4 + t i j 5 + 4 * t i j 6 = large i j)
    (tr : ∀ i, i ≠ 0 → t i 1 1 + t i 2 2 + t i 3 3 + t i 4 4 + t i 5 5 + t i 6 6 = trace i)
    (com : ∀ i j, t i 6 j = t 6 i j)
    (orient : t 1 2 3 ≤ t 1 2 4) :
    t = based := by
  have hn := normalize h
  rw [hn] at μ ν tr com orient
  have eq : ∀ p ∈ reps, act t p = act based p := by
    simp only [reps, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact solve
      (act t (1,1,1)) (act t (1,1,2)) (act t (1,1,3)) (act t (1,1,5)) (act t (1,1,6))
      (act t (1,2,2)) (act t (1,2,3)) (act t (1,2,4)) (act t (1,2,5)) (act t (1,2,6))
      (act t (1,3,3)) (act t (1,3,4)) (act t (1,3,5)) (act t (1,3,6)) (act t (1,4,3))
      (act t (1,4,5)) (act t (1,4,6)) (act t (1,5,5)) (act t (1,5,6)) (act t (1,6,6))
      (act t (2,2,2)) (act t (2,2,3)) (act t (2,2,5)) (act t (2,2,6)) (act t (2,3,3))
      (act t (2,3,4)) (act t (2,3,5)) (act t (2,3,6)) (act t (2,4,3)) (act t (2,4,5))
      (act t (2,4,6)) (act t (2,5,5)) (act t (2,5,6)) (act t (2,6,6)) (act t (3,3,3))
      (act t (3,3,4)) (act t (3,3,5)) (act t (3,3,6)) (act t (3,4,5)) (act t (3,4,6))
      (act t (3,5,4)) (act t (3,5,5)) (act t (3,5,6)) (act t (3,6,4)) (act t (3,6,5))
      (act t (3,6,6)) (act t (5,5,5)) (act t (5,5,6)) (act t (5,6,6)) (act t (6,6,6))
      (com 1 3)
      (com 2 3)
      (com 3 3)
      (com 3 5)
      (μ 1 1 (by decide) (by decide))
      (μ 1 2 (by decide) (by decide))
      (μ 1 3 (by decide) (by decide))
      (μ 1 4 (by decide) (by decide))
      (μ 1 5 (by decide) (by decide))
      (μ 1 6 (by decide) (by decide))
      (μ 2 2 (by decide) (by decide))
      (μ 2 3 (by decide) (by decide))
      (μ 2 4 (by decide) (by decide))
      (μ 2 5 (by decide) (by decide))
      (μ 2 6 (by decide) (by decide))
      (μ 3 3 (by decide) (by decide))
      (μ 3 4 (by decide) (by decide))
      (μ 3 5 (by decide) (by decide))
      (μ 3 6 (by decide) (by decide))
      (μ 4 3 (by decide) (by decide))
      (μ 5 5 (by decide) (by decide))
      (μ 5 6 (by decide) (by decide))
      (μ 6 6 (by decide) (by decide))
      (tr 3 (by decide))
      (tr 6 (by decide))
      (ν 1 1 (by decide) (by decide))
      (ν 1 2 (by decide) (by decide))
      (ν 1 3 (by decide) (by decide))
      (ν 1 4 (by decide) (by decide))
      (ν 1 6 (by decide) (by decide))
      (ν 2 2 (by decide) (by decide))
      (ν 2 3 (by decide) (by decide))
      (ν 2 4 (by decide) (by decide))
      (ν 2 6 (by decide) (by decide))
      (ν 3 3 (by decide) (by decide))
      (ν 3 4 (by decide) (by decide))
      (ν 3 6 (by decide) (by decide))
      orient
  funext i j k
  by_cases hi : i = 0
  · subst i
    rw [h.leftUnit]
    revert j k
    decide
  by_cases hj : j = 0
  · subst j
    rw [h.rightUnit]
    revert i k
    decide
  by_cases hk : k = 0
  · subst k
    rw [h.coeff_unit]
    revert i j
    decide
  rw [hn,based_norm]
  exact eq _ (cover i j k hi hj hk)

end CatLib.MoritaClassification.HeckeCenter.Exceptional
