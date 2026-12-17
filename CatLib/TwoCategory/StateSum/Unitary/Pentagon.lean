/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:55:42 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Lifting
public import CatLib.TwoCategory.Pointed.Unitary

/-! # Unitarization of every finite scalar pentagonator

The pointwise phase projection is a homomorphism. It fixes every
root-of-unity representative from the norm argument for fourth
cohomology. Thus on a finite group the original modification and
its phase differ by an actual identity-degree monoidal gauge.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace Unitary
open Pointed Pointed.Pentagon Structural.Rigidity

/-- The polar part of a nonzero complex scalar. -/
def phase : ℂˣ →* Circle where
  toFun x := ⟨(x : ℂ) / ‖(x : ℂ)‖,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr x.ne_zero)])⟩
  map_one' := Circle.ext (by change ((1 : ℂ) / (‖(1 : ℂ)‖ : ℂ)) = _; simp)
  map_mul' x y := Circle.ext (by
    change (↑(x*y) : ℂ) / (‖(↑(x*y) : ℂ)‖ : ℂ) =
      ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) * ((y : ℂ) / (‖(y : ℂ)‖ : ℂ))
    rw [Units.val_mul,norm_mul,Complex.ofReal_mul,div_mul_div_comm])

@[simp] theorem phase_apply (x : ℂˣ) : (phase x : ℂ) = x / (‖(x : ℂ)‖ : ℂ) := rfl

@[simp] theorem phase_units (z : Circle) : phase (Circle.toUnits z) = z := by
  apply Circle.ext
  simp

theorem phase_eq_of_unit (x : ℂˣ) (h : ‖(x : ℂ)‖ = 1) : Circle.toUnits (phase x) = x := by
  apply Units.ext
  change (phase x : ℂ) = (x : ℂ)
  rw [phase_apply,h,Complex.ofReal_one,div_one]

variable {G H : Type*} [Group G] [Group H]

private theorem ext {A : Type*} [CommGroup A] {L M : Model G A}
    (h : L.scalar = M.scalar) : L = M := by
  apply Model.ext
  rw [← pentagonator_coefficient L.pentagon,← pentagonator_coefficient M.pentagon]
  exact congrArg pentagonator h

/-- Extend a phase-valued model to the multiplicative group of complex units. -/
abbrev complex (N : Model G Circle) := mapModel Circle.toUnits N

/-- Apply the phase projection to all components of the pentagon modification. -/
abbrev polar (M : Model G ℂˣ) := mapModel phase M

@[simp] theorem polar_complex (N : Model G Circle) : polar (complex N) = N := by
  apply ext
  funext a b c d
  exact phase_units _

/-- A complex comparison of circle-valued models can be chosen circle-valued,
for the very same relabelling of degrees, even for infinite groups. -/
theorem gauge_iff (M : Model G Circle) (N : Model H Circle) (f : G →* H) :
    Nonempty (Gauge (complex M) (complex N) f) ↔ Nonempty (Gauge M N f) := by
  constructor
  · rintro ⟨F⟩
    have h : Nonempty (Gauge (polar (complex M)) (polar (complex N)) f) :=
      ⟨mapGauge phase F⟩
    simpa only [polar_complex] using h
  · exact fun ⟨F⟩ => ⟨mapGauge Circle.toUnits F⟩

/-- The pointwise phase of a complex pentagonator on a finite group
is equivalent to the original through a normalized comparison. -/
theorem polar_gauge [Finite G] (M : Model G ℂˣ) :
    Nonempty (Gauge M (complex (polar M)) (MonoidHom.id G)) := by
  let := Fintype.ofFinite G
  obtain ⟨t,⟨F⟩⟩ := exists_table M
  have h : complex (polar (realize t)) = realize t := by
    apply ext
    funext a b c d
    apply phase_eq_of_unit
    exact Complex.norm_eq_one_of_pow_eq_one
      (congrArg Units.val (show (realize t).scalar a b c d ^ Fintype.card G = 1 from
        (t.val a b c d).property)) Fintype.card_pos.ne'
  have E : Nonempty (Gauge (complex (polar M)) (complex (polar (realize t))) (MonoidHom.id G)) :=
    ⟨mapGauge Circle.toUnits (mapGauge phase F)⟩
  rw [h] at E
  exact ⟨F.comp (Gauge.inverse (e := MulEquiv.refl G) E.some)⟩

theorem exists_phase [Finite G] (M : Model G ℂˣ) :
    ∃ N : Model G Circle, Nonempty (Gauge M (mapModel Circle.toUnits N) (MonoidHom.id G)) :=
  ⟨polar M,polar_gauge M⟩

theorem exists_unitary [Finite G] (M : Model G ℂˣ) :
    ∃ N : Model G ℂˣ, Nonempty (Gauge M N (MonoidHom.id G)) ∧
      ∀ a b c d, ‖(N.scalar a b c d : ℂ)‖ = 1 :=
  ⟨complex (polar M),polar_gauge M,fun _ _ _ _ => Circle.norm_coe _⟩

/-- Circle-valued and complex scalar models have exactly the same fixed-degree
gauge classes on a finite group. -/
def classEquiv (G : Type) [Group G] [Finite G] :
    Quotient (gaugeSetoid G Circle) ≃ Quotient (gaugeSetoid G ℂˣ) where
  toFun := Quotient.map complex (fun _ _ ⟨F⟩ => ⟨mapGauge Circle.toUnits F⟩)
  invFun := Quotient.map polar (fun _ _ ⟨F⟩ => ⟨mapGauge phase F⟩)
  left_inv x := by
    induction x using Quotient.inductionOn with | _ M =>
      exact congrArg (Quotient.mk _) (polar_complex M)
  right_inv x := by
    induction x using Quotient.inductionOn with | _ M =>
      exact (Quotient.sound (s := gaugeSetoid G ℂˣ) (a := M) (b := complex (polar M)) (polar_gauge M)).symm

/-- The ordinary fourth cohomology groups have the same classes. -/
def fourthEquiv (G : Type) [Group G] [Finite G] :
    groupCohomology (trivialAssociatorCoefficients G Circle) 4 ≃
    groupCohomology (trivialAssociatorCoefficients G ℂˣ) 4 :=
  (gaugeClasses G Circle).symm.trans ((classEquiv G).trans (gaugeClasses G ℂˣ))

theorem finite_fourth (G : Type) [Group G] [Finite G] :
    Finite (groupCohomology (trivialAssociatorCoefficients G Circle) 4) := by
  let := finite_four_cohomology G ℂ
  exact Finite.of_equiv _ (fourthEquiv G).symm

end Unitary
end CatLib.TwoCategory
