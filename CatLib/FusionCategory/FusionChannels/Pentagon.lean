/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:51:06 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Reassociation
public import CatLib.FusionCategory.FusionChannels.Hexagon

/-! # Propagating scalar pentagons along fusion channels

Projecting to a right-associated four-leaf tree detects its coefficient.
This gives both directions of the passage between the scalar pentagon at `d`
and its categorical form at `GradedVec.line k d`. The categorical induction
then propagates the scalar identity to each allowed output of a fusion.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.FusionChannels

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

/-- The tree `a ⊗ (b ⊗ (c ⊗ d))` in total degree `e`, with channels
`c ⊗ d → z` and `b ⊗ z → t`. -/
def rightFourTree (a b c d e t z : I) :
    Fiber (N.tensor (GradedVec.line k a) (N.tensor (GradedVec.line k b)
      (N.tensor (GradedVec.line k c) (GradedVec.line k d)))) e :=
  N.pure _ _ a t e (lineOne a) (N.rightLineTree b c d t z)

/-- Projecting `c ⊗ d` onto the permitted output `z` retains just those
paths whose innermost channel is `z`. -/
theorem rightFourTree_proj (a b c d e t z : I) (hz : N.allows c d z) (r : I → k) :
    component (N.tensorHom (𝟙 (GradedVec.line k a))
        (N.tensorHom (𝟙 (GradedVec.line k b)) (N.lineProj c d z))) e
          (∑ u, r u • N.rightFourTree a b c d e t u) =
      r z • N.rightLineTree a b z e t := by
  rw [map_sum, Finset.sum_eq_single z]
  · simp only [map_smul, rightFourTree, rightLineTree, tensorHom_pure, component_id,
      N.lineProj_generator c d z hz]
    rfl
  · intro u _ hu
    simp [rightFourTree, rightLineTree, N.lineProj_generator_off c d (Ne.symm hu)]
  · simp

/-- Equality of two four-leaf expansions implies equality of their coefficients
at every permitted path `(t,z)`. -/
theorem rightFourTree_coefficient (a b c d e t z : I)
    (hz : N.allows c d z) (ht : N.allows b z t) (he : N.allows a t e) (r s : I → I → k)
    (h : ∑ i, ∑ j, r i j • N.rightFourTree (k := k) a b c d e i j =
         ∑ i, ∑ j, s i j • N.rightFourTree (k := k) a b c d e i j) :
    r t z = s t z := by
  have h' := congrArg (component (N.tensorHom (𝟙 (GradedVec.line k a))
    (N.tensorHom (𝟙 (GradedVec.line k b)) (N.lineProj c d z))) e) h
  rw [map_sum, map_sum] at h'
  simp_rw [N.rightFourTree_proj a b c d e _ z hz] at h'
  exact N.rightLineTree_coefficient a b z e t ht he (fun u => r u z) (fun u => s u z) h'

namespace SupportedCoefficients
variable {N} (A : N.SupportedCoefficients k)

/-- The matrix pentagon with final input fixed to the label `d`. -/
def ChannelPentagon (d : I) : Prop :=
  ∀ a b c e x p z t : I, ∑ y, A.F a b c p x y * A.F a y d e p t * A.F b c d t y z =
    A.F x c d e p z * A.F a b z e x t

/-- On a forbidden output path `(t,z)` both sides of the scalar pentagon vanish. -/
theorem pentagon_off (a b c d e x p z t : I)
    (h : ¬(N.allows c d z ∧ N.allows b z t ∧ N.allows a t e)) :
    ∑ y, A.F a b c p x y * A.F a y d e p t * A.F b c d t y z =
      A.F x c d e p z * A.F a b z e x t := by
  have hz (y : I) : A.F a b c p x y * A.F a y d e p t * A.F b c d t y z = 0 := by
    by_contra hn
    have h₁ := A.supported _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h₂ := A.supported _ _ _ _ _ _ (right_ne_zero_of_mul hn)
    simp only [Bool.and_eq_true] at h₁ h₂
    exact h ⟨h₂.1.2, h₂.2, h₁.2⟩
  simp only [hz, Finset.sum_const_zero]
  symm
  by_contra hn
  have h₁ := A.supported _ _ _ _ _ _ (left_ne_zero_of_mul hn)
  have h₂ := A.supported _ _ _ _ _ _ (right_ne_zero_of_mul hn)
  simp only [Bool.and_eq_true] at h₁ h₂
  exact h ⟨h₁.1.2, h₂.1.2, h₂.2⟩

/-- On a forbidden input path `(x,p)` both sides of the scalar pentagon vanish. -/
theorem pentagon_off_left (a b c d e x p z t : I)
    (h : ¬(N.allows a b x ∧ N.allows x c p ∧ N.allows p d e)) :
    ∑ y, A.F a b c p x y * A.F a y d e p t * A.F b c d t y z =
      A.F x c d e p z * A.F a b z e x t := by
  have hz (y : I) : A.F a b c p x y * A.F a y d e p t * A.F b c d t y z = 0 := by
    by_contra hn
    have h₁ := A.supported _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h₂ := A.supported _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    simp only [Bool.and_eq_true] at h₁ h₂
    exact h ⟨h₁.1.1.1, h₁.1.1.2, h₂.1.1.2⟩
  simp only [hz, Finset.sum_const_zero]
  symm
  by_contra hn
  have h₁ := A.supported _ _ _ _ _ _ (left_ne_zero_of_mul hn)
  have h₂ := A.supported _ _ _ _ _ _ (right_ne_zero_of_mul hn)
  simp only [Bool.and_eq_true] at h₁ h₂
  exact h ⟨h₂.1.1.1, h₁.1.1.1, h₁.1.1.2⟩

/-- The scalar identities at `d` and the categorical pentagon with final
argument `GradedVec.line k d` are equivalent without any invertibility assumption. -/
theorem channelPentagon_iff (d : I) :
    A.ChannelPentagon d ↔ A.reassociation.PentagonAt (GradedVec.line k d) := by
  let Z := GradedVec.line k d
  change A.ChannelPentagon d ↔ ∀ W X Y : GradedVec k I,
    N.tensorHom (A.forward W X Y) (𝟙 Z) ≫ A.forward W (N.tensor X Y) Z ≫
      N.tensorHom (𝟙 W) (A.forward X Y Z) =
    A.forward (N.tensor W X) Y Z ≫ A.forward W X (N.tensor Y Z)
  constructor
  · intro h W X Y
    apply fourfold_hom_ext
    intro a b c u e i j w x y z
    by_cases hu : d = u
    · subst u
      simp only [component_comp, tensorHom_pure, component_id, forward_pure, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← mul_assoc, h a b c e i j]
    · have hz : z = 0 := @Subsingleton.elim _ (GradedVec.line_off k hu) _ _
      simp [hz]
  · intro h a b c e i j z t
    by_cases path : N.allows c d z ∧ N.allows b z t ∧ N.allows a t e
    · let W := GradedVec.line k a
      let X := GradedVec.line k b
      let Y := GradedVec.line k c
      have he := congrArg (fun f => component f e
        (N.pure (N.tensor (N.tensor W X) Y) Z j d e
          (N.pure (N.tensor W X) Y i c j (N.pure W X a b i (lineOne a) (lineOne b)) (lineOne c)) (lineOne d)))
        (h W X Y)
      simp only [component_comp, tensorHom_pure, component_id, forward_pure,
        map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul] at he
      rw [Finset.sum_comm] at he
      conv_rhs at he => rw [Finset.sum_comm]
      conv_lhs at he =>
        enter [2, u]
        rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← mul_assoc] at he
      exact N.rightFourTree_coefficient a b c d e t z path.1 path.2.1 path.2.2
        (fun v u => ∑ l, A.F a b c j i l * A.F a l d e j v * A.F b c d v l u)
        (fun v u => A.F i c d e j u * A.F a b u e i v) he
    · exact A.pentagon_off a b c d e i j z t path

/-- Propagate the pentagon to an allowed output `c` of `a ⊗ b`.
Only the matrices with last argument `b` need orthogonal columns. -/
theorem channelPentagon_of_fusion {a b c : I} (hc : N.allows a b c)
    (ha : A.ChannelPentagon a) (hb : A.ChannelPentagon b) (cols : A.ColumnsAt b) :
    A.ChannelPentagon c := by
  apply (A.channelPentagon_iff c).mpr
  have h := ((A.channelPentagon_iff a).mp ha).tensor ((A.channelPentagon_iff b).mp hb)
    (A.epi_forward_line cols)
  apply h.of_retract
  refine ⟨N.lineIncl a b c, N.lineProj a b c, ?_⟩
  exact (N.lineIncl_proj (k := k) a b c).trans (ite_eq_left hc)

end SupportedCoefficients
end CatLib.FusionChannels
