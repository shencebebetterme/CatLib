/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:01:54 +08:00
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Lifting a parameter into a truncated polynomial ring -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {E R K : Type} [CommRing E] {q : ℕ}

abbrev Truncated (E : Type) [CommRing E] (q : ℕ) := AdjoinRoot (X ^ q : E[X])
def cut (q : ℕ) : E[X] →+* Truncated E q := AdjoinRoot.mk (X ^ q : E[X])
def ct (q : ℕ) : E →+* Truncated E q := (cut q).comp C
def reduce (h : 0 < q) : Truncated E q →+* E :=
  AdjoinRoot.lift (RingHom.id _) 0 (by rw [eval₂_pow,eval₂_X,zero_pow h.ne'])

theorem cut_eq {a b : E[X]} :
    cut q a = cut q b ↔ ∀ n < q, a.coeff n = b.coeff n := by
  rw [← sub_eq_zero,← map_sub,cut,AdjoinRoot.mk_eq_zero,X_pow_dvd_iff]
  simp only [coeff_sub,sub_eq_zero]

theorem reduce_cut (h : 0 < q) (a : E[X]) : reduce h (cut q a) = a.eval 0 :=
  AdjoinRoot.lift_mk _ _

theorem reduce_ct (h : 0 < q) (x : E) : reduce h (ct q x) = x :=
  (reduce_cut h (C x)).trans eval_C

theorem nil (h : 0 < q) : (RingHom.ker (reduce (E := E) h))^q = ⊥ := by
  have m : RingHom.ker (reduce (E := E) h) ≤ Ideal.span {cut q X} := by
    intro a ha
    obtain ⟨p,rfl⟩ := (show Surjective (cut q : E[X] →+* _) from AdjoinRoot.mk_surjective) a
    rw [Ideal.mem_span_singleton]
    apply _root_.map_dvd
    rw [RingHom.mem_ker,reduce_cut] at ha
    simpa only [map_zero,sub_zero] using dvd_iff_isRoot.mpr (show p.IsRoot 0 from ha)
  apply le_bot_iff.mp
  apply (Ideal.pow_right_mono m q).trans
  rw [Ideal.span_singleton_pow,← map_pow,cut,AdjoinRoot.mk_eq_zero.mpr (dvd_refl _),
    Ideal.span_singleton_eq_bot.mpr rfl]

theorem nil_elem (h : 0 < q) {a : Truncated E q} (z : reduce h a = 0) : a^q = 0 := by
  have m := Ideal.pow_mem_pow (I := RingHom.ker (reduce h)) (RingHom.mem_ker.mpr z) q
  rwa [nil,Ideal.mem_bot] at m

theorem cut_power {p n : ℕ} [Fact p.Prime] [CharP E p]
    (a : Truncated E (p^n)) (h : 0 < p^n) :
    a^(p^n) = ct (p^n) ((reduce h a)^(p^n)) := by
  have z := nil_elem (a := a - ct (p^n) (reduce h a)) h (by rw [map_sub,reduce_ct,sub_self])
  have : CharP (Truncated E (p^n)) p := charP_of_injective_ringHom
    (show Injective (ct (E := E) (p^n)) from LeftInverse.injective (reduce_ct h)) p
  rwa [sub_pow_char_pow,sub_eq_zero,← map_pow] at z

variable {F : Type} [Field F] [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Algebra K F] [Algebra R F] [IsScalarTower R K F]

theorem unit_of_reduce (h : 0 < q) {a : Truncated F q} (z : reduce h a ≠ 0) :
    IsUnit a := by
  have m : IsNilpotent (a - ct q (reduce h a)) :=
    ⟨q,nil_elem h (by rw [map_sub,reduce_ct,sub_self])⟩
  simpa using m.isUnit_add_left_of_commute (z.isUnit.map (ct q)) (Commute.all _ _)

theorem extend_base (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K F] [IsScalarTower R K F] [Algebra.IsSeparable K F]
    (h : 0 < q) (f : R →+* Truncated F q)
    (base : ∀ a, reduce h (f a) = algebraMap R F a) :
    ∃ τ : F →+* Truncated F q, (∀ a, τ (algebraMap R F a) = f a) ∧
      ∀ x, reduce h (τ x) = x := by
  have unit (a : R⁰) : IsUnit (f a) := by
    apply unit_of_reduce h
    rw [base,IsScalarTower.algebraMap_apply R K F]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero a.property))
  let v : K →+* Truncated F q := IsLocalization.lift unit
  have e : (reduce h).comp v = algebraMap K F := by
    apply IsLocalization.ringHom_ext R⁰
    ext a
    rw [RingHom.comp_apply,RingHom.comp_apply,show v (algebraMap R K a) = f a from
      IsLocalization.lift_eq unit a,base,RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
  let := v.toAlgebra
  let g : Truncated F q →ₐ[K] F := ⟨reduce h, RingHom.congr_fun e⟩
  have onto : Surjective g := fun x => ⟨ct q x,reduce_ct h x⟩
  have small : IsNilpotent (RingHom.ker g) := ⟨q,nil h⟩
  have : Algebra.FormallyEtale K F := Algebra.FormallyEtale.of_isSeparable K F
  let τ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K F) g onto small
  refine ⟨τ.toRingHom,fun a => ?_,Algebra.FormallySmooth.liftOfSurjective_apply
    (AlgHom.id K F) g onto small⟩
  rw [IsScalarTower.algebraMap_apply R K F]
  exact (τ.commutes _).trans (IsLocalization.lift_eq unit a)

end CatLib.Frobenius.External.Companion.Affine.Jets
