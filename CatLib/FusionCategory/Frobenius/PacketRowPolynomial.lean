/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:45:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPolynomials

/-! # Universal coordinate polynomials for face equations -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "F" => incident (S := S) n r i

abbrev RowIndex (S : Finset ℕ) (d : ℕ) := (↥S × ↥S × Bool) × Fin d × Option (Fin d)

/-- Each letter has a matrix and an inhomogeneous term. We deliberately
impose no group relations on these indeterminates. -/
def rowPolynomial (d : ℕ) : ChordWord S → Fin d → MvPolynomial (RowIndex S d) ℂ
  | [], _ => 0
  | a :: w, j => MvPolynomial.X (a,j,none) +
    ∑ k : Fin d, MvPolynomial.X (a,j,some k) * rowPolynomial d w k

variable {d : ℕ} (e : Basis (Fin d) ℂ B) (v y : B)

def assignment (i : S) (e : Basis (Fin d) ℂ B) (v y : B) : RowIndex S d → ℂ
  | (a,j,none) => e.coord j (wordRow B i [a] (v,y))
  | (a,j,some k) => e.coord j (B.ρ (letter n r a) (e k))

theorem row_cons (a : ↥S × ↥S × Bool) (w : ChordWord S) :
    wordRow B i (a::w) (v,y) = wordRow B i [a] (v,y) +
      B.ρ (letter n r a) (wordRow B i w (v,y)) := by
  have single : endpoint n r [a] = letter n r a := by simp [endpoint]
  have step : endpoint n r (a::w) = letter n r a * endpoint n r w := endpoint_cons _ _
  have app (u : ChordWord S) : wordRow B i u (v,y) =
      periodMap B i u v - (B.ρ (endpoint n r u) y - y) := rfl
  rw [app,app,app,single,step,periodMap,periodMap,periodMap,map_mul]
  simp only [LinearMap.add_apply,End.mul_apply,LinearMap.zero_apply,map_zero,map_sub]
  abel

theorem coordinate_expansion (L : End ℂ B) (j : Fin d) (z : B) :
    (∑ k, e.coord j (L (e k)) * e.coord k z) = e.coord j (L z) := by
  calc
    _ = e.coord j (L (∑ k, e.repr z k • e k)) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul,map_smul,smul_eq_mul,mul_comm]
      rfl
    _ = _ := by rw [e.sum_repr]

theorem specialize_row (w : ChordWord S) (j : Fin d) :
    MvPolynomial.aeval (assignment B i e v y) (rowPolynomial d w j) =
      e.coord j (wordRow B i w (v,y)) := by
  induction w generalizing j with
  | nil =>
    change MvPolynomial.aeval _ 0 =
      e.coord j (0 - (B.ρ (endpoint n r []) y - y))
    simp [endpoint]
  | cons a w ih =>
    rw [rowPolynomial,map_add,map_sum,row_cons,map_add]
    simp only [map_mul,MvPolynomial.aeval_X,assignment,ih]
    rw [coordinate_expansion]


end CatLib.Frobenius.External.Chord.PacketTest
