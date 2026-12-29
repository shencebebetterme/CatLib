/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:09:36 +08:00
-/
module

public import CatLib.Classification.RankFive.Lpr24.Vanishing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Relations among the LPR24 parameters

The remaining pentagons determine the six rational or proportional
coordinates and the square of the only free phase. The two normalized
solutions differ at the diagonal coefficients of the dual pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Lpr24
open FSymbol.Five
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096

namespace Fixed
variable {P : Data} (h : Fixed P)
include h

theorem K_eq : K P = -2/3 := by
  have p : P.val 1 * P.val 223304 =
      P.val 223303 * P.val 233334 * P.val 233433 +
      (P.val 223304 * P.val 243334 * P.val 233443 + 0) := P.sparse 223330334
  rw [h.entry 223303 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 223304 (1,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 233334 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 233433 (-1,0,1,0,0,0,0,0,-1) (by decide +kernel),
    h.entry 233443 (0,0,1,0,0,0,0,0,0) (by decide +kernel),
    h.entry 243334 (0,0,1,0,0,0,0,0,0) (by decide +kernel)] at p
  simp [monomial,h.A_eq,h.C_eq] at p
  field_simp [K_ne P] at p
  linear_combination -p / 3

theorem B_eq : B P = 1 := by
  have p : B P * P.val 223323 =
      P.val 223323 * B P * B P +
      (P.val 223324 * P.val 242333 * P.val 232343 + 0) := P.sparse 223232333
  rw [h.entry 223323 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 223324 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.vanish 232343 (by decide +kernel),
    h.vanish 242333 (by decide +kernel)] at p
  simp [monomial] at p
  apply mul_left_cancel₀ (B_ne P)
  linear_combination -p

theorem D_eq : D P = 1/2 := by
  have p : P.val 233132 * P.val 332123 =
      P.val 333322 * P.val 323133 * P.val 333322 +
      (P.val 333323 * P.val 333133 * D P +
      (P.val 333324 * P.val 343133 * P.val 333342 + 0)) := P.sparse 333312323
  rw [h.entry 233132 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 323133 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 332123 (-1,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 333133 (1,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 333323 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 333324 (-3,0,-1,0,0,0,0,0,1) (by decide +kernel),
    h.entry 333342 (2,0,1,1,0,0,0,0,-1) (by decide +kernel),
    h.entry 343133 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.vanish 333322 (by decide +kernel)] at p
  simp [monomial,h.A_eq,h.C_eq,h.K_eq] at p
  linear_combination p / 2

theorem H_eq : H P = 1/3 := by
  have p : P.val 223323 * P.val 223323 =
      P.val 222220 * P.val 1 * P.val 223303 +
      (P.val 222222 * P.val 223323 * P.val 223323 + 0) := P.sparse 222332233
  rw [h.entry 222220 (-5,0,0,-1,0,0,0,1,-1) (by decide +kernel),
    h.entry 223303 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 223323 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.vanish 222222 (by decide +kernel)] at p
  simp [monomial,h.A_eq,h.D_eq,h.K_eq] at p
  linear_combination -p / 3

theorem G_eq : G P = -(3/4) * E P := by
  have p : E P * P.val 233333 =
      P.val 233333 * P.val 233333 * E P +
      (P.val 233334 * P.val 243333 * G P + 0) := P.sparse 233333333
  rw [h.entry 233333 (0,0,1,0,0,0,0,0,0) (by decide +kernel),
    h.entry 233334 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 243333 (-2,0,0,0,0,0,0,0,0) (by decide +kernel)] at p
  simp [monomial,h.A_eq,h.C_eq] at p
  linear_combination -p

theorem F_eq : F P = (4/3) * E P := by
  have p : P.val 332333 * E P =
      E P * P.val 332333 * P.val 332333 +
      (F P * P.val 342333 * P.val 332343 + 0) := P.sparse 333233333
  rw [h.entry 332333 (0,0,1,0,0,0,0,0,0) (by decide +kernel),
    h.entry 332343 (1,0,1,0,0,0,0,0,-1) (by decide +kernel),
    h.entry 342333 (0,0,1,0,0,0,0,0,-1) (by decide +kernel)] at p
  simp [monomial,h.A_eq,h.C_eq,h.K_eq] at p
  linear_combination 16 / 9 * p

theorem E_sq : E P ^ 2 = -1/4 := by
  have p : P.val 233333 * P.val 333323 =
      P.val 333322 * P.val 323333 * P.val 333323 +
      (P.val 333323 * E P * E P +
      (P.val 333324 * P.val 343333 * G P + 0)) := P.sparse 333332333
  rw [h.entry 233333 (0,0,1,0,0,0,0,0,0) (by decide +kernel),
    h.entry 323333 (0,0,1,0,0,0,0,0,0) (by decide +kernel),
    h.entry 333323 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 333324 (-3,0,-1,0,0,0,0,0,1) (by decide +kernel),
    h.entry 343333 (4,0,0,0,1,0,0,0,0) (by decide +kernel),
    h.vanish 333322 (by decide +kernel)] at p
  simp [monomial,h.A_eq,h.C_eq,h.K_eq,h.G_eq] at p
  linear_combination -p / 2

theorem unique {Q : Data} (k : Fixed Q) (e : E P = E Q) : P.F = Q.F := by
  funext a b c d x y
  rw [← P.val_tag,← Q.val_tag]
  rcases complete a b c d x y with hz|hm
  · rw [h.vanish _ hz,k.vanish _ hz]
  · rw [h.coordinates _ hm,k.coordinates _ hm]
    simp only [monomial,h.A_eq,h.B_eq,h.C_eq,h.D_eq,h.F_eq,h.G_eq,h.H_eq,h.K_eq,
      k.A_eq,k.B_eq,k.C_eq,k.D_eq,k.F_eq,k.G_eq,k.H_eq,k.K_eq,e]

end Fixed
end CatLib.RankFive.Lpr24
