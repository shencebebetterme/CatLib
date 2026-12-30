/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:47:03 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Graph
public import CatLib.FusionCategory.Connection.WeightedCells

/-! # Quadratic equations for the squares of the H₁ graph -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


abbrev Cells (p : Parameter) := Connection.WeightedCells Edge p.d

namespace Cells
variable {p : Parameter} (M : Cells p)

private theorem flip (x j v z : Vertex)
    (e : Edge x j ∧ Edge x v ∧ Edge v z ∧ Edge j z) :
    M.S x j v z = M.S z v j x := M.rotate x j v z e.1 e.2.1 e.2.2.1 e.2.2.2

theorem square0110 :
    M.S 0 1 1 0 * M.S 1 0 0 1 = p.d 0 * p.d 0 := by
  have h := M.pair 0 1 1 0 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 0 1 0 0 (by decide),
      M.zero 0 1 2 0 (by decide),
      M.zero 0 1 3 0 (by decide)] at h
  simpa using h

theorem square0113 :
    M.S 0 1 1 3 * M.S 1 0 3 1 = p.d 0 * p.d 3 := by
  have h := M.pair 0 1 1 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 0 1 0 3 (by decide),
      M.zero 0 1 2 3 (by decide),
      M.zero 0 1 3 3 (by decide)] at h
  simpa using h

theorem square1332 :
    M.S 1 3 3 2 * M.S 3 1 2 3 = p.d 1 * p.d 2 := by
  have h := M.pair 1 3 3 2 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 1 3 0 2 (by decide),
      M.zero 1 3 1 2 (by decide),
      M.zero 1 3 2 2 (by decide)] at h
  simpa using h

theorem square1333 :
    M.S 1 3 3 3 * M.S 3 1 3 3 = p.d 1 * p.d 3 := by
  have h := M.pair 1 3 3 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 1 3 0 3 (by decide),
      M.zero 1 3 1 3 (by decide),
      M.zero 1 3 2 3 (by decide)] at h
  simpa using h

theorem square1031 :
    M.S 1 0 0 1 * M.S 0 1 1 3 +
      M.S 1 0 3 1 * M.S 3 1 1 3 = 0 := by
  have h := M.pair 1 0 3 1 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      flip M 3 1 1 0 (by decide),
      M.zero 1 0 1 1 (by decide),
      M.zero 1 0 2 1 (by decide)] at h
  simpa using h

theorem square1301 :
    M.S 1 0 3 1 * M.S 0 1 1 0 +
      M.S 1 3 3 1 * M.S 0 1 1 3 = 0 := by
  have h := M.pair 1 3 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      flip M 1 3 0 1 (by decide),
      M.zero 1 3 1 1 (by decide),
      M.zero 1 3 2 1 (by decide)] at h
  simpa using h

theorem square3133 :
    M.S 3 1 1 3 * M.S 1 3 3 3 +
      M.S 3 1 2 3 * M.S 2 3 3 3 +
      M.S 3 1 3 3 * M.S 3 3 3 3 = 0 := by
  have h := M.pair 3 1 3 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 3 1 0 3 (by decide),
      flip M 3 3 3 1 (by decide),
      flip M 3 3 3 2 (by decide)] at h
  simpa using h

theorem square3313 :
    M.S 3 1 3 3 * M.S 1 3 3 1 +
      M.S 3 2 3 3 * M.S 1 3 3 2 +
      M.S 3 3 3 3 * M.S 1 3 3 3 = 0 := by
  have h := M.pair 3 3 1 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 3 3 0 3 (by decide),
      flip M 3 3 1 3 (by decide),
      flip M 3 3 2 3 (by decide)] at h
  simpa using h

theorem square3123 :
    M.S 3 1 1 3 * M.S 1 3 3 2 +
      M.S 3 1 2 3 * M.S 2 3 3 2 +
      M.S 3 1 3 3 * M.S 2 3 3 3 = 0 := by
  have h := M.pair 3 1 2 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 3 1 0 3 (by decide),
      flip M 2 3 3 1 (by decide)] at h
  simpa using h

theorem square3213 :
    M.S 3 1 2 3 * M.S 1 3 3 1 +
      M.S 3 2 2 3 * M.S 1 3 3 2 +
      M.S 3 2 3 3 * M.S 1 3 3 3 = 0 := by
  have h := M.pair 3 2 1 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 3 2 0 3 (by decide),
      flip M 3 2 1 3 (by decide)] at h
  simpa using h

theorem square3333 :
    M.S 3 1 3 3 * M.S 1 3 3 3 +
      M.S 3 2 3 3 * M.S 2 3 3 3 +
      M.S 3 3 3 3 * M.S 3 3 3 3 = p.d 3 * p.d 3 := by
  have h := M.pair 3 3 3 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 3 3 0 3 (by decide),
      flip M 3 3 1 3 (by decide),
      flip M 3 3 3 1 (by decide),
      flip M 3 3 2 3 (by decide),
      flip M 3 3 3 2 (by decide)] at h
  simpa using h

theorem square2333 :
    M.S 2 3 2 3 * M.S 2 3 2 3 +
      M.S 2 3 3 3 * M.S 3 2 3 3 = p.d 2 * p.d 3 := by
  have h := M.pair 2 3 3 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 2 3 0 3 (by decide),
      M.zero 2 3 1 3 (by decide),
      flip M 3 2 3 2 (by decide)] at h
  simpa using h

theorem square2223 :
    M.S 2 2 2 3 * M.S 2 2 3 2 +
      M.S 2 2 3 3 * M.S 2 2 3 3 = p.d 2 * p.d 3 := by
  have h := M.pair 2 2 2 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 2 2 0 3 (by decide),
      M.zero 2 2 1 3 (by decide)] at h
  simpa using h

theorem square2233 :
    M.S 2 2 2 3 * M.S 2 3 2 3 +
      M.S 2 2 3 3 * M.S 3 2 3 3 = 0 := by
  have h := M.pair 2 2 3 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 2 2 0 3 (by decide),
      M.zero 2 2 1 3 (by decide),
      flip M 3 2 3 2 (by decide)] at h
  simpa using h

theorem square2323 :
    M.S 2 3 2 3 * M.S 2 2 3 2 +
      M.S 2 3 3 3 * M.S 2 2 3 3 = 0 := by
  have h := M.pair 2 3 2 3 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 2 3 0 3 (by decide),
      M.zero 2 3 1 3 (by decide)] at h
  simpa using h

theorem square2322 :
    M.S 2 2 3 2 * M.S 2 2 2 2 +
      M.S 2 3 3 2 * M.S 2 2 2 3 = 0 := by
  have h := M.pair 2 3 2 2 (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four,
      M.zero 2 3 0 2 (by decide),
      M.zero 2 3 1 2 (by decide),
      flip M 2 3 2 2 (by decide)] at h
  simpa using h

end Cells

end CatLib.RankFour.HaagerupH1
