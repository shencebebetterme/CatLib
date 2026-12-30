/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:27:31 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.ParityRecoupling
public import CatLib.FusionCategory.FusionChannels.Duality

/-! # Real orthogonal recoupling and the parity cocycle

The nontrivial parity twist preserves the real orthogonal gauge. It
negates the loop of a self-dual odd line by changing only its cup in
the vacuum normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionChannels
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
universe u

theorem lineCup_neg {I k : Type u} [Fintype I] [DecidableEq I] [Field k]
    (N : FusionChannels I) (a : I) (z : k) :
    N.lineCup a (-z) = -(N.lineCup a z) := by
  apply from_line_ext
  change component (N.lineCup a (-z)) N.unit N.unitGenerator =
    -component (N.lineCup a z) N.unit N.unitGenerator
  rw [lineCup_generator,lineCup_generator,neg_smul]

namespace Recoupling

variable {I : Type} [Fintype I] [DecidableEq I] {N : FusionChannels I} (A : N.Recoupling ℂ)
    (p : I → Multiplicative (ZMod 2))
    (hu : p N.unit = 1) (hp : ∀ a b c, N.allows a b c → p c = p a * p b)

theorem parityTwist_real (real : ∀ a b c d x y, star (A.F a b c d x y) = A.F a b c d x y)
    (a b c d x y : I) :
    star ((A.parityTwist p hu hp).F a b c d x y) = (A.parityTwist p hu hp).F a b c d x y := by
  simp only [parityTwist,star_mul',real]
  unfold paritySign parityAssociator
  split <;> simp

theorem parityTwist_vacuum_ne (a : I) (nz : A.F a a a a N.unit N.unit ≠ 0) :
    (A.parityTwist p hu hp).F a a a a N.unit N.unit ≠ 0 :=
  mul_ne_zero (Units.ne_zero (parityAssociator (-1 : ℂˣ) (p a) (p a) (p a))) nz

/-- On an odd self-dual line, the trace of the vacuum-normalized pairing
changes sign. Both sides are written on the common underlying tensor unit. -/
theorem parityTwist_pairing (a : I) (odd : (p a).toAdd = 1) :
    N.lineCup a ((A.parityTwist p hu hp).F a a a a N.unit N.unit)⁻¹ ≫ N.lineCap a =
      -(N.lineCup a (A.F a a a a N.unit N.unit)⁻¹ ≫ N.lineCap a) := by
  have s : paritySign (p a) (p a) (p a) = -1 := by simp [paritySign,parityAssociator,odd]
  simp only [parityTwist,s,neg_one_mul,inv_neg,lineCup_neg,Preadditive.neg_comp]

end Recoupling
end CatLib.FusionChannels
