/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:53:27 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Channels
public import CatLib.NumberTheory.TwelfthRoots

/-! # The corrected rotation on a paired eigenline -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open scoped Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {M : Matrices} {t : ℂ}


open TwelfthRoot

def correction (M : Matrices) (t : ℂ) (i : Copy) : ℂ :=
  t * M.e i.1 * (if i.1 then M.χ i else 1)

def spin (M : Matrices) (t : ℂ) (i : Copy) : ℂ :=
  M.correction t i * M.β i

namespace Normal
variable (s : M.Normal t)
include s

theorem β_cube (i : Copy) : M.β i ^ 3 = M.correction t i := s.B_cube i.1 i.2

theorem correction_sq (i : Copy) :
    M.correction t i * M.correction t i = M.l i.1 := by
  unfold correction
  rw [mul_mul_mul_comm,mul_mul_mul_comm t,s.square,s.laws.e_mul,one_mul,one_mul]
  obtain ⟨_|_,j⟩ := i
  · exact one_mul _
  exact s.χ_sq _

theorem correction_ne (i : Copy) : M.correction t i ≠ 0 :=
  left_ne_zero_of_mul ((s.correction_sq i).symm ▸ s.laws.l_ne i.1)

theorem spin_cube (i : Copy) : M.spin t i ^ 3 = 1 := by
  rw [spin,mul_pow,s.β_cube,← pow_succ,show 3 + 1 = 2 + 2 from rfl,
    pow_add,pow_two,s.correction_sq,s.laws.l_mul]

theorem χ_mate (i : Copy) : M.χ (M.mate t i) = M.χ i * M.η := by
  have r : M.χ i = M.η * M.χ (M.mate t i) := s.H_partner _ _
  rw [r,mul_comm M.η,mul_assoc,s.laws.eta_mul,mul_one]

theorem β_mate (i : Copy) : M.β (M.mate t i) = M.e i.1 * M.β i := s.B_partner _ _

theorem spin_mate (i : Copy) : M.spin t (M.mate t i) = M.spin t i := by
  simp only [spin,correction,mate_fst,s.β_mate,s.χ_mate]
  obtain ⟨_|_,j⟩ := i
  · simp [e]
  change t * M.η * (M.χ (true,j) * M.η) * (M.η * M.β (true,j)) =
    t * M.η * M.χ (true,j) * M.β (true,j)
  rw [← mul_assoc,← mul_assoc, mul_assoc _ M.η M.η,s.laws.eta_mul,mul_one]

theorem exists_angle (i : Copy) : ∃ j : Fin 3, TwelfthRoot.phase (4 * j.val) = M.spin t i :=
  cubeRoots (s.spin_cube i)

end Normal
end CatLib.RankFour.TwoDTwo.Matrices
