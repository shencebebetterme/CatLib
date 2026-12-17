/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:49:47 +08:00
-/
module

public import CatLib.TensorCategory.Extension.CorrectionTorsor
public import CatLib.TensorCategory.Extension.TwistedTwo
public import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Torsors of tensorators and their isomorphisms (EGNO 2.6.1)

Fix the group map and pull the second associator back to the source group.
Equation (2.31) then specifies a gauge. Equation (2.33) describes the
isomorphisms between two gauges. We use Mathlib's group cohomology with
trivial action, writing the coefficient group multiplicatively.
-/

@[expose] public section
noncomputable section
namespace CatLib
namespace AssociatorGauge

open groupCohomology
set_option backward.isDefEq.respectTransparency false

universe u
variable {G A : Type u} [Group G] [CommGroup A]

/-- The tensorator scalars of (2.31). -/
abbrev Gauge (ω η : G → G → G → A) := {j : G → G → A // IsAssociatorGauge ω η j}

/-- The components of (2.32), with the factors ordered as in the bar differential. -/
abbrev Iso (j l : G → G → A) :=
  {s : G → A // ∀ a b, j a b * s (a*b) = l a b * (s b * s a)}

section First

/-- The usual identification of first cohomology for the trivial action
with multiplicative characters. -/
def h1Equiv (G A : Type u) [Group G] [CommGroup A] :
    H1 (trivialAssociatorCoefficients G A) ≃+ Additive (G →* A) :=
  (H1IsoOfIsTrivial (trivialAssociatorCoefficients G A)).toLinearEquiv.toAddEquiv.trans
    { toEquiv := (MonoidHom.toAdditive (α := G) (β := A)).symm.trans Additive.ofMul
      map_add' := fun _ _ => rfl }

variable {j l : G → G → A}

/-- Multiply the components of an isomorphism by a character. -/
def Iso.twist (s : Iso j l) (χ : G →* A) : Iso j l :=
  ⟨fun a => χ a * s.val a, fun a b => by
    dsimp only
    rw [map_mul, mul_left_comm, s.property]
    ac_rfl⟩

/-- The pointwise ratio of two solutions of (2.33) is multiplicative. -/
def Iso.ratio (s t : Iso j l) : G →* A :=
  MonoidHom.mk' (fun a => s.val a / t.val a) fun a b => by
    rw [← mul_div_mul_left_eq_div _ _ (j a b), s.property, t.property,
      mul_div_mul_left_eq_div, ← div_mul_div_comm, mul_comm]

/-- EGNO 2.6.1(i). Provided an isomorphism exists, all isomorphisms form
a torsor for the first cohomology group. -/
@[instance_reducible] def isoTorsor (j l : G → G → A) [Nonempty (Iso j l)] :
    AddTorsor (H1 (trivialAssociatorCoefficients G A)) (Iso j l) where
  vadd ξ s := s.twist (h1Equiv G A ξ).toMul
  vsub s t := (h1Equiv G A).symm (.ofMul (s.ratio t))
  zero_vadd s := by
    change s.twist (h1Equiv G A 0).toMul = s
    rw [map_zero]
    exact Subtype.ext (funext fun a => one_mul (s.val a))
  add_vadd ξ ζ s := by
    change s.twist (h1Equiv G A (ξ + ζ)).toMul =
      (s.twist (h1Equiv G A ζ).toMul).twist (h1Equiv G A ξ).toMul
    rw [map_add]
    exact Subtype.ext (funext fun a =>
      mul_assoc ((h1Equiv G A ξ).toMul a) ((h1Equiv G A ζ).toMul a) (s.val a))
  vsub_vadd' s t := by
    change t.twist (h1Equiv G A ((h1Equiv G A).symm (.ofMul (s.ratio t)))).toMul = s
    rw [AddEquiv.apply_symm_apply]
    exact Subtype.ext (funext fun a => div_mul_cancel (s.val a) (t.val a))
  vadd_vsub' ξ s := by
    change (h1Equiv G A).symm (.ofMul ((s.twist (h1Equiv G A ξ).toMul).ratio s)) = ξ
    apply (h1Equiv G A).symm_apply_eq.mpr
    apply Additive.toMul.injective
    exact MonoidHom.ext fun a => mul_div_cancel_right ((h1Equiv G A ξ).toMul a) (s.val a)

/-- Translation by a first cohomology class multiplies each component by
the corresponding character. -/
theorem iso_vadd_apply [Nonempty (Iso j l)] (ξ : H1 (trivialAssociatorCoefficients G A))
    (s : Iso j l) (a : G) :
    letI := isoTorsor j l
    (ξ +ᵥ s).val a = (h1Equiv G A ξ).toMul a * s.val a := rfl

end First

section Second

variable {ω η : G → G → G → A}

/-- The condition for (2.31) to admit a solution is equality of the
two classes in third cohomology. -/
theorem nonempty_gauge_iff (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) :
    Nonempty (Gauge ω η) ↔ hω.cohomologyClass = hη.cohomologyClass := by
  rw [hω.cohomologyClass_eq_iff]
  exact ⟨fun ⟨j⟩ => ⟨j.val, j.property⟩, fun ⟨j, h⟩ => ⟨⟨j, h⟩⟩⟩

/-- A two-cochain has trivial differential precisely when it is a
two-cocycle for the trivial action. -/
theorem differential_eq_one_iff (z : G → G → A) :
    associatorDifferential z = 1 ↔ IsTwistedTwoCocycle 1 z := by
  constructor
  · intro h a b c
    have eq : associatorCoboundary z a b c = 1 := congrFun (congrFun (congrFun h a) b) c
    exact (div_eq_one.mp eq).symm
  · intro h
    funext a b c
    exact div_eq_one.mpr (h a b c).symm

namespace Gauge

variable (j l m : Gauge ω η)

/-- The ratio of two tensorators with the same associator defect is a cocycle. -/
theorem ratio_cocycle : IsTwistedTwoCocycle 1 (l.val / j.val) := by
  rw [← differential_eq_one_iff, map_div, div_eq_one]
  exact mul_left_cancel (((isAssociatorGauge_iff_mul.mp l.property).symm).trans
    (isAssociatorGauge_iff_mul.mp j.property))

/-- Multiply a tensorator by a two-cocycle. -/
def twist {z : G → G → A} (hz : IsTwistedTwoCocycle 1 z) : Gauge ω η :=
  ⟨j.val * z, isAssociatorGauge_iff_mul.mpr (by
    rw [map_mul, (differential_eq_one_iff z).mpr hz, mul_one]
    exact isAssociatorGauge_iff_mul.mp j.property)⟩

/-- Relative coordinate of `l` based at `j`, the class of `l/j`. -/
def coordinate : H2 (trivialAssociatorCoefficients G A) :=
  (j.ratio_cocycle l).cohomologyClass

theorem coordinate_add : j.coordinate l + l.coordinate m = j.coordinate m := by
  symm
  apply IsTwistedTwoCocycle.cohomologyClass_mul
  rw [mul_comm, div_mul_div_cancel]

@[simp] theorem coordinate_self : j.coordinate j = 0 :=
  add_left_cancel ((j.coordinate_add j j).trans (add_zero _).symm)

/-- The translation from a tensorator to its twist represents precisely
the class of the multiplying cocycle. -/
theorem coordinate_twist {z : G → G → A} (hz : IsTwistedTwoCocycle 1 z) :
    j.coordinate (j.twist hz) = hz.cohomologyClass := by
  apply (IsTwistedTwoCocycle.cohomologyClass_eq_iff _ hz).mpr
  refine ⟨1, fun a b => ?_⟩
  change (j.val a b * z a b / j.val a b) * 1 = z a b * (1 * 1)
  simp

theorem coordinate_surjective : Function.Surjective j.coordinate := by
  intro ξ
  obtain ⟨z, hz, h⟩ := exists_twistedTwoCocycle_of_class (1 : G →* MulAut A) ξ
  exact ⟨j.twist hz, (j.coordinate_twist hz).trans h⟩

/-- The relative coordinates agree exactly when the two tensorators
are related by a solution to the monoidality square (2.32). -/
theorem coordinate_eq_iff :
    j.coordinate l = j.coordinate m ↔ Nonempty (Iso l.val m.val) := by
  refine (IsTwistedTwoCocycle.cohomologyClass_eq_iff (j.ratio_cocycle l)
    (j.ratio_cocycle m)).trans ?_
  have eq (s : G → A) (a b : G) :
      (l.val / j.val) a b * s (a*b) = (m.val / j.val) a b * (s b * s a) ↔
        l.val a b * s (a*b) = m.val a b * (s b * s a) := by
    simp only [Pi.div_apply, div_mul_eq_mul_div, div_left_inj]
  exact ⟨fun ⟨s, h⟩ => ⟨⟨s, fun a b => (eq s a b).mp (h a b)⟩⟩,
    fun ⟨s⟩ => ⟨s.val, fun a b => (eq s.val a b).mpr (s.property a b)⟩⟩

end Gauge

/-- Gauge equivalence is the existence of a solution of (2.33). It
makes sense even if there are no tensorators for the given group map. -/
def isomorphism (ω η : G → G → G → A) : Setoid (Gauge ω η) where
  r j l := Nonempty (Iso j.val l.val)
  iseqv := {
    refl j := (j.coordinate_eq_iff j j).mp rfl
    symm := fun {j l} h => (j.coordinate_eq_iff l j).mp ((j.coordinate_eq_iff j l).mpr h).symm
    trans := fun {j l m} h g => (j.coordinate_eq_iff j m).mp
      (((j.coordinate_eq_iff j l).mpr h).trans ((j.coordinate_eq_iff l m).mpr g)) }

/-- The tensorator classes for a fixed group homomorphism. -/
abbrev Classes (ω η : G → G → G → A) := Quotient (isomorphism ω η)

/-- The class of a gauge. -/
def classOf (j : Gauge ω η) : Classes ω η := Quotient.mk _ j

theorem classOf_eq_iff (j l : Gauge ω η) :
    classOf j = classOf l ↔ Nonempty (Iso j.val l.val) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Choosing one tensorator identifies the classes with second cohomology. -/
def Gauge.classification (j : Gauge ω η) :
    Classes ω η ≃ H2 (trivialAssociatorCoefficients G A) :=
  (Quotient.congr (Equiv.refl (Gauge ω η))
    (show ∀ l m, (isomorphism ω η).r l m ↔ (Setoid.ker j.coordinate).r l m from
      fun l m => (j.coordinate_eq_iff l m).symm)).trans
    (Setoid.quotientKerEquivOfSurjective _ j.coordinate_surjective)

@[simp] theorem Gauge.classification_classOf (j l : Gauge ω η) :
    j.classification (classOf l) = j.coordinate l := rfl

/-- The choice of an origin depends only on its class. -/
theorem Gauge.classification_eq (j l : Gauge ω η) (h : Nonempty (Iso j.val l.val)) :
    j.classification = l.classification := by
  apply Equiv.ext
  intro x
  refine Quotient.inductionOn x fun m => ?_
  have zero : j.coordinate l = 0 :=
    ((j.coordinate_eq_iff j l).mpr h).symm.trans j.coordinate_self
  change j.coordinate m = l.coordinate m
  rw [← j.coordinate_add l m, zero, zero_add]

/-- An intrinsic chart with a chosen gauge *class* as origin. -/
def chart (x : Classes ω η) : Classes ω η ≃ H2 (trivialAssociatorCoefficients G A) :=
  Quotient.liftOn x Gauge.classification Gauge.classification_eq

theorem chart_add (x y z : Classes ω η) : chart x y + chart y z = chart x z := by
  refine Quotient.inductionOn x fun j => ?_
  refine Quotient.inductionOn y fun l => ?_
  exact Quotient.inductionOn z fun m => j.coordinate_add l m

@[simp] theorem chart_self (x : Classes ω η) : chart x x = 0 :=
  Quotient.inductionOn x Gauge.coordinate_self

/-- EGNO 2.6.1(ii). The group of second cohomology classes acts freely
and transitively on the nonempty set of tensorator classes. The action
and difference are intrinsic, without a chosen base gauge. -/
@[instance_reducible] def classesTorsor (ω η : G → G → G → A) [Nonempty (Gauge ω η)] :
    AddTorsor (H2 (trivialAssociatorCoefficients G A)) (Classes ω η) where
  nonempty := Nonempty.map classOf inferInstance
  vadd ξ x := (chart x).symm ξ
  vsub x y := chart y x
  zero_vadd x := (chart x).symm_apply_eq.mpr (chart_self x).symm
  add_vadd ξ ζ x := by
    change (chart x).symm (ξ + ζ) = (chart ((chart x).symm ζ)).symm ξ
    apply (chart x).injective
    rw [Equiv.apply_symm_apply, ← chart_add x ((chart x).symm ζ),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, add_comm]
  vsub_vadd' x y := (chart y).symm_apply_apply x
  vadd_vsub' ξ x := (chart x).apply_symm_apply ξ

/-- Subtraction computes the cohomology class of the ratio. -/
theorem classes_vsub (l j : Gauge ω η) :
    letI : Nonempty (Gauge ω η) := ⟨j⟩
    letI := classesTorsor ω η
    classOf l -ᵥ classOf j = (j.ratio_cocycle l).cohomologyClass := rfl

/-- The second cohomology action multiplies a tensorator by a representative
two-cocycle, independently of its representative. -/
theorem classes_vadd (j : Gauge ω η) {z : G → G → A} (hz : IsTwistedTwoCocycle 1 z) :
    letI : Nonempty (Gauge ω η) := ⟨j⟩
    letI := classesTorsor ω η
    let ξ : H2 (trivialAssociatorCoefficients G A) := hz.cohomologyClass
    ξ +ᵥ classOf j = classOf (j.twist hz) :=
  j.classification.symm_apply_eq.mpr (j.coordinate_twist hz).symm

end Second

end AssociatorGauge
end CatLib
