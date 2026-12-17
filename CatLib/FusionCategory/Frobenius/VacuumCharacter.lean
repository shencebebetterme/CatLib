/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:27:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScaleStabilizer

/-! # The vacuum characters of a normalized vertex gauge

The channel a ⊗ a* → 1 is one-dimensional. Its basis change is a
unit, and the ratio of the two opposite vacuum characters controls
the change of the vacuum coefficient of the associator.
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

namespace Vacuum
variable {F : Type} [Field F] (P : N.RigidForm F)

theorem allowed (a : I) (i : M) :
    N.allows a (P.dual a) N.unit i = decide (i = N.unitSlot) := by
  simpa only [P.invol a] using P.uniqueVac (P.dual a) i

theorem dual_unit : P.dual N.unit = N.unit := by
  have h := P.uniqueVac N.unit N.unitSlot
  simpa [N.unit_right] using h

def entry (a : I) (u : N.VertexGauge k) :=
  (N.vertexAction k a (P.dual a) N.unit u).val N.unitSlot N.unitSlot

theorem entry_mul (a : I) (u v : N.VertexGauge k) :
    entry P a (u*v) = entry P a u * entry P a v := by
  rw [entry,map_mul,Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single N.unitSlot]
  · rfl
  · intro i _ hi
    rw [VertexGauge.inactive v _ _ _ i _ (by simp [allowed P a,hi]),ite_eq_right hi,mul_zero]
  · simp

theorem entry_one (a : I) : entry P a (1 : N.VertexGauge k) = 1 := by simp [entry]

def char (k : Type) [Field k] (a : I) : N.VertexGauge k →* kˣ where
  toFun u := ⟨entry P a u, entry P a u⁻¹,
    by rw [← entry_mul,mul_inv_cancel,entry_one], by rw [← entry_mul,inv_mul_cancel,entry_one]⟩
  map_one' := Units.ext (entry_one P a)
  map_mul' u v := Units.ext (entry_mul P a u v)

@[simp] theorem char_unit (u : N.VertexGauge k) : char P k N.unit u = 1 := by
  apply Units.ext
  change entry P N.unit u = 1
  simp [entry]

theorem char_scale (s : LineScales N k) (a : I) :
    char P k a s.gauge = s.z a * s.z (P.dual a) := by
  apply Units.ext
  change entry P a s.gauge = _
  rw [entry,s.active _ _ _ _ _ (by simp [allowed P a]),ite_eq_left rfl,
    LineScales.ratio,s.unit,div_one]

theorem vertex_diag (a : I) (u : N.VertexGauge k) (i : M) :
    (N.vertexAction k a (P.dual a) N.unit u).val N.unitSlot i =
      if i = N.unitSlot then entry P a u else 0 := by
  by_cases hi : i = N.unitSlot
  · subst i
    rw [ite_eq_left rfl]
    rfl
  · have he := congrArg (fun A : Matrix M M k => A N.unitSlot i)
      (vertex_comm u a (P.dual a) N.unit).eq
    simpa [mask,diagonal_mul,mul_diagonal,allowed P a,hi] using he.symm

theorem transform (A : N.Recoupling k) (a : I) (u : N.VertexGauge k) :
    (u • A).F a (P.dual a) a a N.vacuum N.vacuum * entry P (P.dual a) u =
      entry P a u * A.F a (P.dual a) a a N.vacuum N.vacuum := by
  let b := P.dual a
  have he : (u • A).forward a b a a N.unit N.unit *
      (N.rightGauge k a b a a N.unit u).val =
      (N.leftGauge k a b a a N.unit u).val * A.forward a b a a N.unit N.unit := by
    rw [Recoupling.smul_forward,gaugeForward,changeBasis_intertwines]
  let p := (N.unitSlot,N.unitSlot)
  have h := congrArg (fun X : SlotPair M k => X p p) he
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single p, Finset.sum_eq_single p] at h
  · change _ * ((N.vertexAction k b a N.unit u).val N.unitSlot N.unitSlot *
        (N.vertexAction k a N.unit a u).val N.unitSlot N.unitSlot) =
      ((N.vertexAction k a b N.unit u).val N.unitSlot N.unitSlot *
        (N.vertexAction k N.unit a a u).val N.unitSlot N.unitSlot) * _ at h
    rw [vertex_right,vertex_left,Units.val_one,Matrix.one_apply_eq,mul_one,mul_one] at h
    rw [entry, P.invol]
    exact h
  · rintro ⟨i,j⟩ _ hij
    change ((N.vertexAction k a (P.dual a) N.unit u).val N.unitSlot i *
      (N.vertexAction k N.unit a a u).val N.unitSlot j) * _ = 0
    rw [vertex_diag P,vertex_left,Units.val_one,Matrix.one_apply]
    split_ifs with hi hj <;> first | exact (hij (Prod.ext hi hj.symm)).elim | simp
  · simp
  · rintro ⟨i,j⟩ _ hij
    change _ * ((N.vertexAction k b a N.unit u).val i N.unitSlot *
      (N.vertexAction k a N.unit a u).val j N.unitSlot) = 0
    rw [vertex_right, Units.val_one,Matrix.one_apply]
    by_cases hi : i = N.unitSlot
    · have hj : j ≠ N.unitSlot := fun hj => hij (Prod.ext hi hj)
      simp [hj]
    · rw [VertexGauge.inactive u _ _ _ i _ (by simp [b,P.uniqueVac,hi])]
      simp [hi]
  · simp

end Vacuum
end CatLib.Frobenius
