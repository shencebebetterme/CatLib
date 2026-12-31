/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:28:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParameterPoints
public import CatLib.FusionCategory.Frobenius.AnalyticPoints

/-! # Complex points of a principal polynomial chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Parameters

open MvPolynomial

variable {J B R : Type} [CommRing B] [CommRing R] {e : B →+* R}
    {x : J → R} {D : Subring R} {b : MvPolynomial J B} (h : Parameters e x D b)

variable [Algebra B ℂ]

def locus (b : MvPolynomial J B) := {v : J → ℂ | aeval v b ≠ 0}

theorem continuous_eval (a : MvPolynomial J B) :
    Continuous (fun v : J → ℂ => aeval v a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul,aeval_X]; exact hp.mul (continuous_apply _)

theorem isOpen (b : MvPolynomial J B) : IsOpen (locus b) :=
  isOpen_ne_fun (continuous_eval b) continuous_const

def toLocus (φ : let _ := h.scalars; Point B D) : locus b :=
  let _ := h.scalars
  ⟨φ.hom ∘ h.var,by
    change aeval _ _ ≠ 0
    rw [← h.apply_map]
    exact (h.unit_map.map φ.hom).ne_zero⟩

def fromLocus (v : locus b) : let _ := h.scalars; Point B D :=
  let _ := h.scalars
  Point.mk (h.extend v.val (isUnit_iff_ne_zero.mpr v.property))

theorem from_apply (v : locus b) (a) : let _ := h.scalars; (h.fromLocus v).hom (h.map a) = aeval v.val a :=
  by exact h.extend_map _ _ _

theorem continuous_from : Continuous h.fromLocus := by
  let _ := h.scalars
  rw [Point.continuous_iff]
  intro d
  obtain ⟨n,a,e⟩ := h.frac d
  have t (v : locus b) :
      (h.fromLocus v).hom d = aeval v.val a / (aeval v.val b)^n := by
    refine (eq_div_iff (pow_ne_zero n v.property)).mpr ?_
    rw [← h.from_apply,← h.from_apply,← map_pow,← map_mul,e]
  simp_rw [t]
  exact ((continuous_eval a).comp continuous_subtype_val).div
    (((continuous_eval b).comp continuous_subtype_val).pow n) (fun v => pow_ne_zero n v.property)

def homeo : let _ := h.scalars; Point B D ≃ₜ locus b :=
  let _ := h.scalars
  { toFun := h.toLocus
    invFun := h.fromLocus
    left_inv := fun φ => by
      apply Point.ext
      intro d
      obtain ⟨n,a,e⟩ := h.frac d
      have w (t) : (h.fromLocus (h.toLocus φ)).hom (h.map t) = φ.hom (h.map t) :=
        (h.from_apply _ _).trans (h.apply_map _ _).symm
      apply mul_right_cancel₀ (pow_ne_zero n (h.unit_map.map φ.hom).ne_zero)
      conv => lhs; rw [← w,← map_pow,← map_mul,e,w]
      rw [← map_pow,← map_mul,e]
    right_inv := fun v => Subtype.ext (funext fun i => h.extend_var _ _ i)
    continuous_toFun := (continuous_pi fun i => Point.continuous (h.var i)).subtype_mk _
    continuous_invFun := h.continuous_from }

theorem locally [Finite J] : let _ := h.scalars; LocallyPathConnectedSpace (Point B D) := by
  let _ := h.scalars
  have := (isOpen b).locallyPathConnectedSpace
  exact h.homeo.symm.locallyPathConnectedSpace

end Parameters

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
