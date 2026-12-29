/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:54:31 +08:00
-/
module

public import CatLib.Models.SlTwo.Category
public import CatLib.Modular.PositiveTwist

/-!
# The parity change of the sl₂ ribbon

The parity of each output channel is the sum of the input parities.
Multiplying the twist by a character of this grading preserves balancing
and dual compatibility, with no change of the underlying braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : ℕ} (s : ℂ) (hs : s ^ 2 = 1)

include hs in
theorem parity_character (a b c : Weight k) (h : (channels k).allows a b c) :
    s ^ c.val = s ^ a.val * s ^ b.val := by
  rw [allows_iff,fusion_eq_one_iff] at h
  obtain ⟨n,hn⟩ := h.2.1
  have u : s ^ (a.val + b.val + c.val) = 1 := by
    rw [hn,← two_mul,pow_mul,hs,one_pow]
  rw [pow_add,pow_add] at u
  calc
    s ^ c.val = (s ^ a.val * s ^ b.val * s ^ c.val) * s ^ c.val := by rw [u,one_mul]
    _ = s ^ a.val * s ^ b.val := by rw [mul_assoc,← sq,pow_right_comm,hs,one_pow,mul_one]

def parityTwist (a : Weight k) : ℂˣ :=
  (Units.mk0 s (fun h => by rw [h] at hs; norm_num at hs)) ^ a.val * twistUnit k a

theorem parityTwist_val (a : Weight k) :
    (parityTwist s hs a : ℂ) = s ^ a.val * twist k a := by
  rw [parityTwist,Units.val_mul,Units.val_pow_eq_pow_val]
  rfl

theorem parity_balancing (a b c : Weight k) (h : (channels k).allows a b c) :
    (parityTwist s hs c : ℂ) = (parityTwist s hs a : ℂ) * (parityTwist s hs b : ℂ) *
      crossing k a b c * crossing k b a c := by
  rw [parityTwist_val,parityTwist_val,parityTwist_val,parity_character s hs a b c h,
    crossing_balancing k a b c h]
  ring

namespace RecouplingData
variable (M : RecouplingData k)

/-- The sl₂ ribbon multiplied by the sign on odd weights. -/
def signedRibbon : RibbonStructure M.Category :=
  M.recoupling.ribbon (crossing k) (parityTwist s hs) M.braiding_hom (channels_symmetric k)
    (parity_balancing s hs) (fun a b h => congrArg (parityTwist s hs) ((allows_vacuum k a b).mp h))

theorem signedTwist_line (a : Weight k) :
    (M.signedRibbon s hs).θ.hom.app (M.line a) = (s ^ a.val * twist k a) • 𝟙 (M.line a) := by
  rw [← parityTwist_val s hs a]
  apply FusionChannels.from_line_ext
  rfl

theorem signedTwistScalar (a : Weight k) :
    twistScalar ℂ (M.signedRibbon s hs) (M.labels a) = s ^ a.val * twist k a :=
  twistScalar_of_iso (C := M.Category) (k := ℂ) _ _ (SimpleClass.repOfIso (M.line a))
    (M.signedTwist_line s hs a)

theorem signedRibbon_one : M.signedRibbon 1 (one_pow 2) = M.ribbon := by
  have h : (parityTwist 1 (one_pow 2) : Weight k → ℂˣ) = twistUnit k := by
    ext a
    rw [parityTwist_val,one_pow,one_mul]
    rfl
  unfold signedRibbon
  simp only [h]
  rfl

end RecouplingData
end CatLib.SlTwo
