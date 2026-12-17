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

/-! # Identifying the eight-object based ring by linear equations

Use the cyclic coordinates `xᵢⱼₖ = [Xᵢ Xⱼ : Xₖ*]`. Up to cyclic permutation
and duality there are 77 unknowns away from the tensor unit.
We use the constant coefficient in the basis 1, φ and the difference
between the φ coefficient and the constant coefficient. These give
nonnegative equations for products of nonunit simples, and suffice
without any information about traces or central objects.
The ambiguity between labels 3 and 4 is resolved by one inequality.
-/

@[expose] public section
namespace CatLib.MoritaClassification.HeckeCenter.Eight
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
private theorem solve (x111 x112 x113 x115 x116 x117 x122 x123 x124
   x125 x126 x127 x133 x134 x135 x136 x137 x143
   x145 x146 x147 x155 x156 x157 x166 x167 x177
   x222 x223 x225 x226 x227 x233 x234 x235 x236
   x237 x243 x245 x246 x247 x255 x256 x257 x266
   x267 x277 x333 x334 x335 x336 x337 x345 x346
   x347 x354 x355 x356 x357 x364 x365 x366 x367
   x374 x375 x376 x377 x555 x556 x557 x566 x567
   x577 x666 x667 x677 x777 : ℕ)
    (e0 : x113 + x113 + x115 + 4 * x116 + 8 * x117 = 0)
    (e1 : x111 + x112 + x115 + 4 * x116 + 4 * x117 = 1)
    (e2 : x123 + x124 + x125 + 4 * x126 + 8 * x127 = 1)
    (e3 : x112 + x122 + x125 + 4 * x126 + 4 * x127 = 0)
    (e4 : x133 + x134 + x135 + 4 * x136 + 8 * x137 = 1)
    (e5 : x113 + x124 + x135 + 4 * x136 + 4 * x137 = 1)
    (e6 : x143 + x133 + x145 + 4 * x146 + 8 * x147 = 1)
    (e7 : x113 + x123 + x145 + 4 * x146 + 4 * x147 = 1)
    (e9 : x115 + x125 + x155 + 4 * x156 + 4 * x157 = 1)
    (e10 : x146 + x136 + x156 + 4 * x166 + 8 * x167 = 8)
    (e11 : x116 + x126 + x156 + 4 * x166 + 4 * x167 = 4)
    (e12 : x147 + x137 + x157 + 4 * x167 + 8 * x177 = 12)
    (e15 : x223 + x223 + x225 + 4 * x226 + 8 * x227 = 0)
    (e16 : x122 + x222 + x225 + 4 * x226 + 4 * x227 = 1)
    (e17 : x233 + x234 + x235 + 4 * x236 + 8 * x237 = 1)
    (e18 : x123 + x223 + x235 + 4 * x236 + 4 * x237 = 1)
    (e19 : x243 + x233 + x245 + 4 * x246 + 8 * x247 = 1)
    (e20 : x124 + x223 + x245 + 4 * x246 + 4 * x247 = 1)
    (e22 : x125 + x225 + x255 + 4 * x256 + 4 * x257 = 1)
    (e23 : x246 + x236 + x256 + 4 * x266 + 8 * x267 = 8)
    (e24 : x126 + x226 + x256 + 4 * x266 + 4 * x267 = 4)
    (e25 : x247 + x237 + x257 + 4 * x267 + 8 * x277 = 12)
    (e28 : x333 + x334 + x335 + 4 * x336 + 8 * x337 = 2)
    (e29 : x133 + x233 + x335 + 4 * x336 + 4 * x337 = 1)
    (e30 : x334 + x334 + x345 + 4 * x346 + 8 * x347 = 1)
    (e33 : x135 + x235 + x355 + 4 * x356 + 4 * x357 = 2)
    (e34 : x336 + x364 + x365 + 4 * x366 + 8 * x367 = 12)
    (e35 : x136 + x236 + x365 + 4 * x366 + 4 * x367 = 8)
    (e36 : x337 + x374 + x375 + 4 * x376 + 8 * x377 = 20)
    (e37 : x137 + x237 + x375 + 4 * x376 + 4 * x377 = 12)
    (e39 : x334 + x334 + x354 + 4 * x364 + 8 * x374 = 1)
    (e42 : x145 + x245 + x355 + 4 * x365 + 4 * x375 = 2)
    (e48 : x155 + x255 + x555 + 4 * x556 + 4 * x557 = 4)
    (e49 : x356 + x365 + x556 + 4 * x566 + 8 * x567 = 20)
    (e50 : x156 + x256 + x556 + 4 * x566 + 4 * x567 = 12)
    (e51 : x357 + x375 + x557 + 4 * x567 + 8 * x577 = 32)
    (e54 : x366 + x366 + x566 + 4 * x666 + 8 * x667 = 79)
    (e55 : x166 + x266 + x566 + 4 * x666 + 4 * x667 = 49)
    (e56 : x367 + x376 + x567 + 4 * x667 + 8 * x677 = 128)
    (e59 : x377 + x377 + x577 + 4 * x677 + 8 * x777 = 207)
    (orient : x123 ≤ x124) :
    x111 = 1 ∧
    x112 = 0 ∧
    x113 = 0 ∧
    x115 = 0 ∧
    x116 = 0 ∧
    x117 = 0 ∧
    x122 = 0 ∧
    x123 = 0 ∧
    x124 = 1 ∧
    x125 = 0 ∧
    x126 = 0 ∧
    x127 = 0 ∧
    x133 = 0 ∧
    x134 = 1 ∧
    x135 = 0 ∧
    x136 = 0 ∧
    x137 = 0 ∧
    x143 = 0 ∧
    x145 = 1 ∧
    x146 = 0 ∧
    x147 = 0 ∧
    x155 = 1 ∧
    x156 = 0 ∧
    x157 = 0 ∧
    x166 = 0 ∧
    x167 = 1 ∧
    x177 = 1 ∧
    x222 = 1 ∧
    x223 = 0 ∧
    x225 = 0 ∧
    x226 = 0 ∧
    x227 = 0 ∧
    x233 = 0 ∧
    x234 = 0 ∧
    x235 = 1 ∧
    x236 = 0 ∧
    x237 = 0 ∧
    x243 = 1 ∧
    x245 = 0 ∧
    x246 = 0 ∧
    x247 = 0 ∧
    x255 = 1 ∧
    x256 = 0 ∧
    x257 = 0 ∧
    x266 = 0 ∧
    x267 = 1 ∧
    x277 = 1 ∧
    x333 = 1 ∧
    x334 = 0 ∧
    x335 = 1 ∧
    x336 = 0 ∧
    x337 = 0 ∧
    x345 = 1 ∧
    x346 = 0 ∧
    x347 = 0 ∧
    x354 = 1 ∧
    x355 = 1 ∧
    x356 = 0 ∧
    x357 = 0 ∧
    x364 = 0 ∧
    x365 = 0 ∧
    x366 = 1 ∧
    x367 = 1 ∧
    x374 = 0 ∧
    x375 = 0 ∧
    x376 = 1 ∧
    x377 = 2 ∧
    x555 = 2 ∧
    x556 = 0 ∧
    x557 = 0 ∧
    x566 = 1 ∧
    x567 = 2 ∧
    x577 = 3 ∧
    x666 = 5 ∧
    x667 = 7 ∧
    x677 = 12 ∧
    x777 = 19 := by
  obtain ⟨h113,h115,h116,h117⟩ : x113 = 0 ∧ x115 = 0 ∧ x116 = 0 ∧ x117 = 0 := by
    clear * - e0
    omega
  obtain ⟨h112,h122,h125,h126,h127⟩ : x112 = 0 ∧ x122 = 0 ∧ x125 = 0 ∧ x126 = 0 ∧ x127 = 0 := by
    clear * - e3
    omega
  obtain ⟨h223,h225,h226,h227⟩ : x223 = 0 ∧ x225 = 0 ∧ x226 = 0 ∧ x227 = 0 := by
    clear * - e15
    omega
  obtain ⟨h111,h222⟩ : x111 = 1 ∧ x222 = 1 := by
    clear * - e1 e16 h112 h115 h116 h117 h122 h225 h226 h227
    omega
  obtain ⟨h123,h124⟩ : x123 = 0 ∧ x124 = 1 := by
    clear * - e2 h125 h126 h127 orient
    omega
  obtain ⟨h135,h136,h137,h145,h146,h147⟩ : x135 = 0 ∧ x136 = 0 ∧ x137 = 0 ∧ x145 = 1 ∧ x146 = 0 ∧ x147 = 0 := by
    clear * - e5 e7 h113 h123 h124
    omega
  obtain ⟨h133,h134,h143⟩ : x133 = 0 ∧ x134 = 1 ∧ x143 = 0 := by
    clear * - e4 e6 h135 h136 h137 h145 h146 h147
    omega
  obtain ⟨h155,h156,h157⟩ : x155 = 1 ∧ x156 = 0 ∧ x157 = 0 := by
    clear * - e9 h115 h125
    omega
  obtain ⟨h166,h167⟩ : x166 = 0 ∧ x167 = 1 := by
    clear * - e10 e11 h146 h136 h156 h116 h126
    omega
  have h177 : x177 = 1 := by
    clear * - e12 h147 h137 h157 h167
    omega
  obtain ⟨h235,h236,h237,h245,h246,h247⟩ : x235 = 1 ∧ x236 = 0 ∧ x237 = 0 ∧ x245 = 0 ∧ x246 = 0 ∧ x247 = 0 := by
    clear * - e18 e20 h123 h124 h223
    omega
  obtain ⟨h233,h234,h243⟩ : x233 = 0 ∧ x234 = 0 ∧ x243 = 1 := by
    clear * - e17 e19 h235 h236 h237 h245 h246 h247
    omega
  obtain ⟨h255,h256,h257⟩ : x255 = 1 ∧ x256 = 0 ∧ x257 = 0 := by
    clear * - e22 h125 h225
    omega
  obtain ⟨h266,h267⟩ : x266 = 0 ∧ x267 = 1 := by
    clear * - e23 e24 h246 h236 h256 h126 h226
    omega
  have h277 : x277 = 1 := by
    clear * - e25 h247 h237 h257 h267
    omega
  obtain ⟨h334,h345,h346,h347⟩ : x334 = 0 ∧ x345 = 1 ∧ x346 = 0 ∧ x347 = 0 := by
    clear * - e30
    omega
  obtain ⟨h354,h364,h374⟩ : x354 = 1 ∧ x364 = 0 ∧ x374 = 0 := by
    clear * - e39 h334
    omega
  obtain ⟨h335,h336,h337⟩ : x335 = 1 ∧ x336 = 0 ∧ x337 = 0 := by
    clear * - e29 h133 h233
    omega
  have h333 : x333 = 1 := by
    clear * - e28 h334 h335 h336 h337
    omega
  obtain ⟨h355,h356,h357⟩ : x355 = 1 ∧ x356 = 0 ∧ x357 = 0 := by
    clear * - e33 h135 h235
    omega
  obtain ⟨h365,h375⟩ : x365 = 0 ∧ x375 = 0 := by
    clear * - e42 h145 h245 h355
    omega
  obtain ⟨h366,h367⟩ : x366 = 1 ∧ x367 = 1 := by
    clear * - e34 e35 h336 h364 h365 h136 h236
    omega
  obtain ⟨h376,h377⟩ : x376 = 1 ∧ x377 = 2 := by
    clear * - e36 e37 h337 h374 h375 h137 h237
    omega
  obtain ⟨h555,h556,h557⟩ : x555 = 2 ∧ x556 = 0 ∧ x557 = 0 := by
    clear * - e48 h155 h255
    omega
  obtain ⟨h566,h567⟩ : x566 = 1 ∧ x567 = 2 := by
    clear * - e49 e50 h356 h365 h556 h156 h256
    omega
  have h577 : x577 = 3 := by
    clear * - e51 h357 h375 h557 h567
    omega
  obtain ⟨h666,h667⟩ : x666 = 5 ∧ x667 = 7 := by
    clear * - e54 e55 h366 h566 h166 h266
    omega
  have h677 : x677 = 12 := by
    clear * - e56 h367 h376 h567 h667
    omega
  have h777 : x777 = 19 := by
    clear * - e59 h377 h577 h677
    omega
  exact ⟨h111,h112,h113,h115,h116,h117,h122,h123,h124,h125,
   h126,h127,h133,h134,h135,h136,h137,h143,h145,h146,
   h147,h155,h156,h157,h166,h167,h177,h222,h223,h225,
   h226,h227,h233,h234,h235,h236,h237,h243,h245,h246,
   h247,h255,h256,h257,h266,h267,h277,h333,h334,h335,
   h336,h337,h345,h346,h347,h354,h355,h356,h357,h364,
   h365,h366,h367,h374,h375,h376,h377,h555,h556,h557,
   h566,h567,h577,h666,h667,h677,h777⟩

/-- The multiplication table in the order of the row of module rank eight. -/
def based : FusionTable 8 :=
  ![![![1,0,0,0,0,0,0,0],
       ![0,1,0,0,0,0,0,0],
       ![0,0,1,0,0,0,0,0],
       ![0,0,0,1,0,0,0,0],
       ![0,0,0,0,1,0,0,0],
       ![0,0,0,0,0,1,0,0],
       ![0,0,0,0,0,0,1,0],
       ![0,0,0,0,0,0,0,1]],
    ![![0,1,0,0,0,0,0,0],
       ![1,1,0,0,0,0,0,0],
       ![0,0,0,1,0,0,0,0],
       ![0,0,1,1,0,0,0,0],
       ![0,0,0,0,0,1,0,0],
       ![0,0,0,0,1,1,0,0],
       ![0,0,0,0,0,0,0,1],
       ![0,0,0,0,0,0,1,1]],
    ![![0,0,1,0,0,0,0,0],
       ![0,0,0,0,1,0,0,0],
       ![1,0,1,0,0,0,0,0],
       ![0,0,0,0,0,1,0,0],
       ![0,1,0,0,1,0,0,0],
       ![0,0,0,1,0,1,0,0],
       ![0,0,0,0,0,0,0,1],
       ![0,0,0,0,0,0,1,1]],
    ![![0,0,0,1,0,0,0,0],
       ![0,0,0,0,0,1,0,0],
       ![0,1,0,1,0,0,0,0],
       ![0,0,0,0,1,1,0,0],
       ![1,1,0,0,0,1,0,0],
       ![0,0,1,1,1,1,0,0],
       ![0,0,0,0,0,0,1,1],
       ![0,0,0,0,0,0,1,2]],
    ![![0,0,0,0,1,0,0,0],
       ![0,0,1,0,1,0,0,0],
       ![0,0,0,0,0,1,0,0],
       ![1,0,1,0,0,1,0,0],
       ![0,0,0,1,0,1,0,0],
       ![0,1,0,1,1,1,0,0],
       ![0,0,0,0,0,0,1,1],
       ![0,0,0,0,0,0,1,2]],
    ![![0,0,0,0,0,1,0,0],
       ![0,0,0,1,0,1,0,0],
       ![0,0,0,0,1,1,0,0],
       ![0,1,0,1,1,1,0,0],
       ![0,0,1,1,1,1,0,0],
       ![1,1,1,1,1,2,0,0],
       ![0,0,0,0,0,0,1,2],
       ![0,0,0,0,0,0,2,3]],
    ![![0,0,0,0,0,0,1,0],
       ![0,0,0,0,0,0,0,1],
       ![0,0,0,0,0,0,0,1],
       ![0,0,0,0,0,0,1,1],
       ![0,0,0,0,0,0,1,1],
       ![0,0,0,0,0,0,1,2],
       ![1,0,0,1,1,1,5,7],
       ![0,1,1,1,1,2,7,12]],
    ![![0,0,0,0,0,0,0,1],
       ![0,0,0,0,0,0,1,1],
       ![0,0,0,0,0,0,1,1],
       ![0,0,0,0,0,0,1,2],
       ![0,0,0,0,0,0,1,2],
       ![0,0,0,0,0,0,2,3],
       ![0,1,1,1,1,2,7,12],
       ![1,1,1,2,2,3,12,19]]]

def dual : Fin 8 → Fin 8 := ![0,1,2,4,3,5,6,7]

def alpha : Fin 8 → ℕ := ![1,0,0,1,1,1,4,8]
def beta : Fin 8 → ℕ := ![0,1,1,1,1,2,8,12]

def prodA (i j : Fin 8) := alpha i * alpha j + beta i * beta j
def prodB (i j : Fin 8) := alpha i * beta j + beta i * alpha j + beta i * beta j

def small (i j : Fin 8) := prodA i j - (if dual i = j then 1 else 0)
def large (i j : Fin 8) := prodB i j + (if dual i = j then 1 else 0) - prodA i j

private abbrev P := Fin 8 × Fin 8 × Fin 8

private def pick (p q : P) : P :=
  if 64*p.1.val + 8*p.2.1.val + p.2.2.val ≤ 64*q.1.val + 8*q.2.1.val + q.2.2.val then p else q

private def key (i j k : Fin 8) : P :=
  pick (pick (i,j,k) (pick (j,k,i) (k,i,j)))
    (pick (dual k,dual j,dual i)
      (pick (dual j,dual i,dual k) (dual i,dual k,dual j)))

private def act (t : FusionTable 8) (p : P) := t p.1 p.2.1 (dual p.2.2)

private def norm (t : FusionTable 8) (i j k : Fin 8) :=
  act t (key i j (dual k))

private theorem normalize {t : FusionTable 8} (h : t.Laws 0 dual) : t = norm t := by
  have choose (a b : P) (u : ℕ) (x : u = act t a) (y : u = act t b) :
      u = act t (pick a b) := by unfold pick; split <;> assumption
  have tri (i j k : Fin 8) :
      t i j (dual k) = act t (pick (i,j,k) (pick (j,k,i) (k,i,j))) :=
    choose _ _ _ rfl (choose _ _ _ (h.coeff_cyclic i j k)
      ((h.coeff_cyclic i j k).trans (h.coeff_cyclic j k i)))
  have step (i j k : Fin 8) : t i j (dual k) = act t (key i j k) := by
    refine choose _ _ _ (tri i j k) (Eq.trans ?_ (tri (dual k) (dual j) (dual i)))
    exact (h.dual_mul i j (dual k)).trans (h.coeff_cyclic (dual k) (dual j) (dual i)).symm
  funext i j k
  unfold norm
  exact (congrArg (t i j) (h.dual_involutive k).symm).trans (step i j (dual k))

private def reps : List P :=
  [(1,1,1),(1,1,2),(1,1,3),(1,1,5),(1,1,6),(1,1,7),(1,2,2),
   (1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,7),(1,3,3),(1,3,4),
   (1,3,5),(1,3,6),(1,3,7),(1,4,3),(1,4,5),(1,4,6),(1,4,7),
   (1,5,5),(1,5,6),(1,5,7),(1,6,6),(1,6,7),(1,7,7),(2,2,2),
   (2,2,3),(2,2,5),(2,2,6),(2,2,7),(2,3,3),(2,3,4),(2,3,5),
   (2,3,6),(2,3,7),(2,4,3),(2,4,5),(2,4,6),(2,4,7),(2,5,5),
   (2,5,6),(2,5,7),(2,6,6),(2,6,7),(2,7,7),(3,3,3),(3,3,4),
   (3,3,5),(3,3,6),(3,3,7),(3,4,5),(3,4,6),(3,4,7),(3,5,4),
   (3,5,5),(3,5,6),(3,5,7),(3,6,4),(3,6,5),(3,6,6),(3,6,7),
   (3,7,4),(3,7,5),(3,7,6),(3,7,7),(5,5,5),(5,5,6),(5,5,7),
   (5,6,6),(5,6,7),(5,7,7),(6,6,6),(6,6,7),(6,7,7),(7,7,7)]

private theorem cover : ∀ i j k, i ≠ 0 → j ≠ 0 → k ≠ 0 → key i j (dual k) ∈ reps := by
  intro i
  fin_cases i <;> decide +kernel

private theorem based_norm : based = norm based := by
  funext i j k
  revert j k
  fin_cases i <;> decide +kernel

/-- Uniqueness under the elementary dimension and duality constraints. -/
theorem identify {t : FusionTable 8} (h : t.Laws 0 dual)
    (μ : ∀ i j, i ≠ 0 → j ≠ 0 → t i j 3 + t i j 4 + t i j 5 + 4 * t i j 6 + 8 * t i j 7 = small i j)
    (ν : ∀ i j, i ≠ 0 → j ≠ 0 → t i j 1 + t i j 2 + t i j 5 + 4 * t i j 6 + 4 * t i j 7 = large i j)
    (orient : t 1 2 4 ≤ t 1 2 3) :
    t = based := by
  have hn := normalize h
  rw [hn] at μ ν orient
  have eq : ∀ p ∈ reps, act t p = act based p := by
    simp only [reps, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact solve
      (act t (1,1,1)) (act t (1,1,2)) (act t (1,1,3)) (act t (1,1,5)) (act t (1,1,6))
      (act t (1,1,7)) (act t (1,2,2)) (act t (1,2,3)) (act t (1,2,4)) (act t (1,2,5))
      (act t (1,2,6)) (act t (1,2,7)) (act t (1,3,3)) (act t (1,3,4)) (act t (1,3,5))
      (act t (1,3,6)) (act t (1,3,7)) (act t (1,4,3)) (act t (1,4,5)) (act t (1,4,6))
      (act t (1,4,7)) (act t (1,5,5)) (act t (1,5,6)) (act t (1,5,7)) (act t (1,6,6))
      (act t (1,6,7)) (act t (1,7,7)) (act t (2,2,2)) (act t (2,2,3)) (act t (2,2,5))
      (act t (2,2,6)) (act t (2,2,7)) (act t (2,3,3)) (act t (2,3,4)) (act t (2,3,5))
      (act t (2,3,6)) (act t (2,3,7)) (act t (2,4,3)) (act t (2,4,5)) (act t (2,4,6))
      (act t (2,4,7)) (act t (2,5,5)) (act t (2,5,6)) (act t (2,5,7)) (act t (2,6,6))
      (act t (2,6,7)) (act t (2,7,7)) (act t (3,3,3)) (act t (3,3,4)) (act t (3,3,5))
      (act t (3,3,6)) (act t (3,3,7)) (act t (3,4,5)) (act t (3,4,6)) (act t (3,4,7))
      (act t (3,5,4)) (act t (3,5,5)) (act t (3,5,6)) (act t (3,5,7)) (act t (3,6,4))
      (act t (3,6,5)) (act t (3,6,6)) (act t (3,6,7)) (act t (3,7,4)) (act t (3,7,5))
      (act t (3,7,6)) (act t (3,7,7)) (act t (5,5,5)) (act t (5,5,6)) (act t (5,5,7))
      (act t (5,6,6)) (act t (5,6,7)) (act t (5,7,7)) (act t (6,6,6)) (act t (6,6,7))
      (act t (6,7,7)) (act t (7,7,7))
      (μ 1 1 (by decide) (by decide))
      (ν 1 1 (by decide) (by decide))
      (μ 2 1 (by decide) (by decide))
      (ν 2 1 (by decide) (by decide))
      (μ 4 1 (by decide) (by decide))
      (ν 4 1 (by decide) (by decide))
      (μ 3 1 (by decide) (by decide))
      (ν 3 1 (by decide) (by decide))
      (ν 5 1 (by decide) (by decide))
      (μ 6 1 (by decide) (by decide))
      (ν 6 1 (by decide) (by decide))
      (μ 7 1 (by decide) (by decide))
      (μ 2 2 (by decide) (by decide))
      (ν 2 2 (by decide) (by decide))
      (μ 4 2 (by decide) (by decide))
      (ν 4 2 (by decide) (by decide))
      (μ 3 2 (by decide) (by decide))
      (ν 3 2 (by decide) (by decide))
      (ν 5 2 (by decide) (by decide))
      (μ 6 2 (by decide) (by decide))
      (ν 6 2 (by decide) (by decide))
      (μ 7 2 (by decide) (by decide))
      (μ 4 4 (by decide) (by decide))
      (ν 4 4 (by decide) (by decide))
      (μ 3 4 (by decide) (by decide))
      (ν 5 4 (by decide) (by decide))
      (μ 6 4 (by decide) (by decide))
      (ν 6 4 (by decide) (by decide))
      (μ 7 4 (by decide) (by decide))
      (ν 7 4 (by decide) (by decide))
      (μ 4 3 (by decide) (by decide))
      (ν 5 3 (by decide) (by decide))
      (ν 5 5 (by decide) (by decide))
      (μ 6 5 (by decide) (by decide))
      (ν 6 5 (by decide) (by decide))
      (μ 7 5 (by decide) (by decide))
      (μ 6 6 (by decide) (by decide))
      (ν 6 6 (by decide) (by decide))
      (μ 7 6 (by decide) (by decide))
      (μ 7 7 (by decide) (by decide))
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

end CatLib.MoritaClassification.HeckeCenter.Eight
