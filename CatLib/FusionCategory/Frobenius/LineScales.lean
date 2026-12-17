/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:25:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidTransport

/-! # Normalized rescaling of the simple lines

The scalar z(a)z(b)/z(c) acts on the allowed slots of each vertex.
Both bracketings then act with the same scalar z(a)z(b)z(c)/z(d)
on the allowed paths, independently of the intermediate label.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionMultiplicity FusionMultiplicity.Rules Matrix Slots
open scoped Kronecker Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k]

structure LineScales (N : Rules I M) (k : Type) [Field k] where
  z : I → kˣ
  unit : z N.unit = 1

namespace LineScales
variable (s : LineScales N k)

def ratio (a b c : I) := s.z a * s.z b / s.z c

def gauge : N.VertexGauge k := fun t =>
  Units.map (Matrix.scalar (N.VertexSlots t) : k →+* _) (s.ratio t.val.1 t.val.2.1 t.val.2.2)

omit [Fintype I] in
theorem active (a b c : I) (i j : M) (h : N.allows a b c i) :
    (N.vertexAction k a b c s.gauge).val i j = if i = j then ↑(s.ratio a b c) else 0 := by
  unfold vertexAction
  split
  · change extend (fun l => N.allows a b c l) (Matrix.scalar _ (s.ratio a b c).val) i j = _
    by_cases e : i = j
    · subst j
      simp [extend,h]
    · by_cases hj : N.allows a b c j <;> simp [extend,h,hj,scalar_apply,diagonal_apply,e,Subtype.ext_iff]
  · rename_i hn
    have hr : s.ratio a b c = 1 := by
      by_cases ha : a = N.unit
      · subst a
        rw [N.unit_left,decide_eq_true_eq] at h
        simp [ratio,s.unit,h.1]
      · have hb : b = N.unit := by_contra fun hb => hn ⟨ha,hb⟩
        subst b
        rw [N.unit_right,decide_eq_true_eq] at h
        simp [ratio,s.unit,h.1]
    rw [hr]
    exact Matrix.one_apply

omit [Fintype I] in
theorem mask_mul (a b c : I) :
    N.mask k a b c * (N.vertexAction k a b c s.gauge).val =
      (s.ratio a b c).val • N.mask k a b c := by
  ext i j
  rw [mask,diagonal_mul,Matrix.smul_apply,diagonal_apply]
  by_cases h : N.allows a b c i
  · rw [s.active a b c i j h]
    split_ifs <;> simp
  · simp [h]

omit [Fintype I] in
theorem mul_mask (a b c : I) :
    (N.vertexAction k a b c s.gauge).val * N.mask k a b c =
      (s.ratio a b c).val • N.mask k a b c :=
  (vertex_comm s.gauge a b c).eq.trans (s.mask_mul a b c)

def triple (a b c d : I) : k := ↑(s.z a * s.z b * s.z c / s.z d)

omit [Fintype I] in
theorem left (a b c d x : I) :
    (N.leftGauge k a b c d x s.gauge).val * N.leftMask k a b c d x =
      s.triple a b c d • N.leftMask k a b c d x := by
  change ((N.vertexAction k a b x s.gauge).val ⊗ₖ (N.vertexAction k x c d s.gauge).val) * _ = _
  rw [leftMask,← mul_kronecker_mul,s.mul_mask,s.mul_mask,smul_kronecker,kronecker_smul,
    smul_smul,← Units.val_mul]
  have h : s.ratio a b x * s.ratio x c d = s.z a * s.z b * s.z c / s.z d := by
    unfold ratio
    rw [mul_div_assoc', ← mul_assoc, div_mul_cancel]
  rw [h]
  rfl

omit [Fintype I] in
theorem right (a b c d y : I) :
    (N.rightGauge k a b c d y s.gauge).val * N.rightMask k a b c d y =
      s.triple a b c d • N.rightMask k a b c d y := by
  change ((N.vertexAction k b c y s.gauge).val ⊗ₖ (N.vertexAction k a y d s.gauge).val) * _ = _
  rw [rightMask,← mul_kronecker_mul,s.mul_mask,s.mul_mask,smul_kronecker,kronecker_smul,
    smul_smul,← Units.val_mul]
  have h : s.ratio b c y * s.ratio a y d = s.z a * s.z b * s.z c / s.z d := by
    unfold ratio
    rw [mul_comm (s.z a) (s.z y), mul_div_assoc', ← mul_assoc,
      div_mul_cancel, mul_comm _ (s.z a), ← mul_assoc]
  rw [h]
  rfl

end LineScales
end CatLib.Frobenius
