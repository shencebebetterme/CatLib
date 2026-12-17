/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:28:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumCharacter

/-! # Matching the vacuum channels

Two systems of vacuum characters compatible with the same associator
differ by a function constant on dual pairs. A single choice of square
root for each value gives a normalized rescaling that realizes the
difference, even for self-dual labels.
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

def coeff (A : N.Recoupling k) (a : I) :=
  A.F a (P.dual a) a a N.vacuum N.vacuum

theorem ratio_symm (r : F →+* k) (u : N.VertexGauge k) (t : I → kˣ)
    (h : ∀ a, coeff P (u • P.data.map r) a * (t (P.dual a)).val =
      (t a).val * r (coeff P P.data a)) (a : I) :
    t a / char P k a u = t (P.dual a) / char P k (P.dual a) u := by
  have e : coeff P (u • P.data.map r) a * (char P k (P.dual a) u).val =
      (char P k a u).val * r (coeff P P.data a) := transform P _ a u
  apply div_eq_div_iff_mul_eq_mul.mpr
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  apply mul_right_cancel₀ (show r (coeff P P.data a) ≠ 0 from ((P.invertible a).map r).ne_zero)
  calc
    _ = ((t a).val * r (coeff P P.data a)) * (char P k (P.dual a) u).val := by ac_rfl
    _ = (t (P.dual a)).val * (coeff P (u • P.data.map r) a * (char P k (P.dual a) u).val) := by
      rw [← h a]; ac_rfl
    _ = _ := by rw [e,mul_assoc]

variable [IsAlgClosed k]

theorem root_unit (x : kˣ) : ∃ y : kˣ, y * y = x := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq x.val zero_lt_two
  rw [sq] at h
  have hn : z ≠ 0 := fun hz => x.ne_zero (by rw [← h,hz,zero_mul])
  exact ⟨Units.mk0 z hn,Units.ext h⟩

theorem correction (r : F →+* k) (u : N.VertexGauge k) (t : I → kˣ)
    (ht : t N.unit = 1)
    (h : ∀ a, coeff P (u • P.data.map r) a * (t (P.dual a)).val =
      (t a).val * r (coeff P P.data a)) :
    ∃ s : LineScales N k, ∀ a, char P k a (u * s.gauge) = t a := by
  choose root hr using root_unit (k := k)
  let z (x : kˣ) := if x = 1 then 1 else root x
  have hz (x : kˣ) : z x * z x = x := by
    by_cases e : x = 1
    · simp [z,e]
    · simpa only [z,ite_eq_right e] using hr x
  let s : LineScales N k := ⟨fun a => z (t a / char P k a u), by simp [ht,z]⟩
  refine ⟨s, fun a => ?_⟩
  rw [map_mul,char_scale]
  change char P k a u * (z _ * z _) = _
  rw [← ratio_symm P r u t h a,hz,mul_div_cancel]

end Vacuum
end CatLib.Frobenius
