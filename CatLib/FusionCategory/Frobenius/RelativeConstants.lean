/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:34:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompleteSpan
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Relative algebraic closure of the lifted constant ring -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {B R k K : Type} [CommRing B] [CommRing R] [Field k] [Field K] [Algebra k K]
    {p : ℕ} {s : B →+* k} {r : R →+* K} [IsDomain R] [Algebra B R]
    {x : R}

namespace Constants

open Polynomial

structure Compatible (p : ℕ) (s : B →+* k) (r : R →+* K) : Prop where
  base : Reduction p s
  top : Reduction p r
  nonunit : ¬ IsUnit (p:B)
  inj : Injective (algebraMap B R)
  commute : ∀ b, r (algebraMap B R b) = algebraMap k K (s b)

namespace Compatible

variable (c : Compatible p s r)
include c

theorem residue [Nonempty (NormalizedGCDMonoid B)] [IsAlgClosed k]
    (h : IsAlgebraic B x) : ∃ b, r x = r (algebraMap B R b) := by
  let _ := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid B))
  obtain ⟨P,nz,e⟩ := h
  have t := eval₂_primPart_eq_zero c.inj nz (s := x) e
  have ne : P.primPart.map s ≠ 0 := by
    intro z
    apply c.nonunit
    apply isPrimitive_iff_isUnit_of_C_dvd.mp P.isPrimitive_primPart
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← c.base.ker,← coeff_map,z,coeff_zero]
  have root : ((P.primPart.map s).map (algebraMap k K)).IsRoot (r x) := by
    rw [IsRoot.def,eval_map,eval₂_map,
      show (algebraMap k K).comp s = r.comp (algebraMap B R) from RingHom.ext
        (fun b => (c.commute b).symm),← hom_eval₂,t,map_zero]
  obtain ⟨a,ha⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot ne root
  obtain ⟨b,rfl⟩ := c.base.onto a
  exact ⟨b,by rw [c.commute,ha]⟩

theorem ring [Nonempty (NormalizedGCDMonoid B)] [IsAlgClosed k] [CharZero R] [Fact p.Prime]
    [IsDomain B] [IsAdicComplete (Ideal.span {(p:B)}) B] [IsAdicComplete (Ideal.span {(p:R)}) R]
    (h : IsAlgebraic B x) : ∃ b, algebraMap B R b = x := by
  let v := fun _ : Unit => (1:R)
  have step (z : R) (t : IsAlgebraic B z) :
      ∃ a, ∃ y, IsAlgebraic B y ∧ z = linearForm (algebraMap B R) v a + (p:R)*y := by
    obtain ⟨b,u⟩ := c.residue t
    obtain ⟨y,eq⟩ := (c.top.ker (z-algebraMap B R b)).mp (by rw [map_sub,u,sub_self])
    refine ⟨fun _ => b,y,?_,by simp [linearForm,v,← eq]⟩
    apply IsAlgebraic.of_mul (y := (p:R))
    · exact mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    · rw [← map_natCast (algebraMap B R)]
      exact isAlgebraic_algebraMap _
    rw [← eq]
    exact t.sub (isAlgebraic_algebraMap b)
  obtain ⟨b,e⟩ := complete_span p (algebraMap B R) v (IsAlgebraic B) step x h
  exact ⟨b (),by simpa [linearForm,v] using e.symm⟩

end Compatible
end Constants

namespace Constants

omit [IsDomain R] in
theorem field {F L : Type} [Field F] [Field L] [Algebra B F] [IsFractionRing B F]
    [Algebra R L] [IsFractionRing R L] [Algebra B L] [IsScalarTower B R L]
    [Algebra F L] [IsScalarTower B F L] [IsDomain B] [IsIntegrallyClosed R]
    (rel : ∀ x : R, IsAlgebraic B x → ∃ b, algebraMap B R b = x)
    (z : L) (h : IsAlgebraic F z) : ∃ y : F, algebraMap F L y = z := by
  have : Algebra.IsAlgebraic B F := by
    constructor
    intro x
    obtain ⟨a,b,m,rfl⟩ := IsFractionRing.div_surjective B x
    have z := (map_ne_zero_iff _ (IsFractionRing.injective B F)).mpr (nonZeroDivisors.ne_zero m)
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero z) (isAlgebraic_algebraMap b)
      (by rw [mul_div_cancel₀ _ z]; exact isAlgebraic_algebraMap a)
  obtain ⟨b,hb,t⟩ := (h.restrictScalars B).exists_integral_multiple
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (t.tower_top (A := R))
  have u : IsAlgebraic B x := (isAlgebraic_algebraMap_iff (IsFractionRing.injective R L)).mp
    (by rw [hx]; exact t.isAlgebraic)
  obtain ⟨a,rfl⟩ := rel x u
  refine ⟨algebraMap B F a / algebraMap B F b,?_⟩
  rw [map_div₀,div_eq_iff ((map_ne_zero_iff _ (algebraMap F L).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective B F)).mpr hb))]
  rw [Algebra.smul_def,← IsScalarTower.algebraMap_apply B R L] at hx
  rwa [← IsScalarTower.algebraMap_apply B F L,← IsScalarTower.algebraMap_apply B F L,mul_comm]

end Constants

end CatLib.Frobenius.External.Companion.Specialization
