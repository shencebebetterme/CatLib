/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:54:15 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Spectrum
public import CatLib.Classification.RankFour.TwoDTwo.Spins
public import CatLib.Classification.RankFour.TwoDTwo.Tetrahedron

/-! # Reading all vacuum channels from the spectral parameters -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000

namespace Spectrum
open TwelfthRoot
open scoped Classical

variable {M : Matrices} {t : ℂ} {X : Spectrum}


structure Matches (X : Spectrum) (M : Matrices) (t : ℂ) : Prop where
  normal : M.Normal t
  line : phase (minus X.line) = M.sign
  skew : phase (minus X.skew) = M.η
  transpose : phase (minus X.transpose) = t
  slide : ∀ i, phase (X.χ i) = M.χ i
  angle : ∀ i, phase (4 * (X.angle i).val) = M.spin t i

namespace Matches
variable (u : X.Matches M t)
include u

theorem ℓ (g : Bool) : phase (X.ℓ g) = M.l g := by
  cases g
  · exact zero
  exact u.line

theorem e (g : Bool) : phase (X.e g) = M.e g := by
  cases g
  · exact zero
  exact u.skew

theorem sign (g : Bool) : phase (minus (X.sign g)) = M.l g * t := by
  rw [Spectrum.sign,minus_xor,u.transpose,← u.ℓ]
  rfl

theorem mate (i : Copy) : X.mate i = M.mate t i := by
  have a : M.η = 1 ↔ X.skew = false := by rw [← u.skew,phase_minus]; cases X.skew <;> norm_num
  have b : M.l i.1 * t = 1 ↔ X.sign i.1 = false := by
    rw [← u.sign,phase_minus]; cases X.sign i.1 <;> norm_num
  simp only [Spectrum.mate,cross,Matrices.mate,Matrices.partner,Matrices.orthogonal,a,b]
  cases X.skew <;> cases X.sign i.1 <;> simp

theorem correction (i : Copy) :
    phase (minus X.transpose + X.e i.1 + if i.1 then X.χ i else 0) = M.correction t i := by
  rw [add,add,u.e,u.transpose,Matrices.correction]
  split <;> simp only [u.slide,zero]

theorem β (i : Copy) : phase (X.β i) = M.β i := by
  rw [Spectrum.β,add,opposite_phase,u.correction,u.angle,Matrices.spin,
    inv_mul_cancel_left₀ (u.normal.correction_ne i)]

theorem p (i : Copy) : phase (X.p i) = M.p t i := by
  unfold Spectrum.p Matrices.p Matrices.weight
  split
  · rw [add,u.ℓ,u.transpose]
  exact zero

theorem q (i : Copy) : phase (X.q i) * (t * M.C) = M.q t i := by
  rw [Spectrum.q,add,add,u.ℓ,u.transpose,opposite_phase,add,u.β,u.p]
  have n : M.β i * M.p t i ≠ 0 := mul_ne_zero (u.normal.β_nz i) (u.normal.weight_ne i.1 i.2)
  apply mul_left_cancel₀ n
  rw [mul_assoc (M.β i) _ (M.q t i),u.normal.βpq,← mul_assoc,
    mul_left_comm (M.β i * M.p t i), mul_inv_cancel₀ n,mul_one,
    mul_assoc,← mul_assoc t,u.normal.square,one_mul]

theorem w (i j k : Copy) : phase (X.w i j k) = M.w i j k := by
  unfold Spectrum.w Matrices.w Matrices.mark Matrices.phase
  simp only [bit]
  have b : phase (minus false) = 1 := zero
  rcases i with ⟨_|_,_⟩ <;> rcases j with ⟨_|_,_⟩ <;> rcases k with ⟨_|_,_⟩ <;> simp [u.line,b]

theorem act (i j : Copy) : phase (X.act i j) = M.act i j := by
  unfold Spectrum.act Matrices.act
  split
  · exact u.slide j
  exact zero

theorem twist (i j : Copy) : phase (X.twist i j) = M.phase (some i) (some j) := by
  unfold Spectrum.twist Matrices.phase
  simp only [bit]
  have b : phase (minus false) = 1 := zero
  rcases i with ⟨_|_,_⟩ <;> rcases j with ⟨_|_,_⟩ <;> simp [u.line,b]

end Matches
end Spectrum
end CatLib.RankFour.TwoDTwo
