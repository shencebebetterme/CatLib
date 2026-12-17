/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:18:15 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Corrections
public import Mathlib.Algebra.Torsor.Defs

/-! # The third cohomology torsor of associator corrections

For a fixed graded tensor bifunctor, quotient the successful pentagon
corrections by the scalar tensorators intertwining their actual associators.
When this quotient is inhabited, `H³(G,kˣ)` acts freely and transitively.
On representatives the action is `[z] +ᵥ [j] = [j*z]` and subtraction
is `[l] -ᵥ [j] = [l/j]`. No choice of an origin enters either operation.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8 on choices of associativity constraints in a graded extension.
-/

@[expose] public section
noncomputable section
open CategoryTheory groupCohomology
namespace CatLib
set_option backward.isDefEq.respectTransparency false
universe u

section
variable {G P : Type*} [Group G] [CommGroup P]

/-- The multiplicative differential `δ : C²(G,P) → C³(G,P)` for trivial coefficients. -/
def associatorDifferential : (G → G → P) →* (G → G → G → P) where
  toFun := associatorCoboundary
  map_one' := by ext; simp [associatorCoboundary]
  map_mul' := by
    intro q r
    funext a b c
    simp only [Pi.mul_apply, associatorCoboundary, div_eq_mul_inv, mul_inv]
    ac_rfl

/-- The two-cochain gauge relation as an equality of three-cochains. -/
theorem isAssociatorGauge_iff_mul {j l : G → G → G → P} {q : G → G → P} :
    IsAssociatorGauge j l q ↔ j = l * associatorDifferential q :=
  ⟨fun h => funext fun a => funext fun b => funext (h a b),
    fun h a b c => congrFun (congrFun (congrFun h a) b) c⟩

end

/-- Multiplying representative associator cocycles adds their classes in `H³(G,P)`. -/
theorem IsAssociatorCocycle.cohomologyClass_mul {G P : Type u} [Group G] [CommGroup P]
    {j l r : G → G → G → P} (hj : IsAssociatorCocycle j) (hl : IsAssociatorCocycle l)
    (hr : IsAssociatorCocycle r) (e : r = j * l) :
    hr.cohomologyClass = hj.cohomologyClass + hl.cohomologyClass := by
  subst r
  unfold cohomologyClass
  rw [← map_add]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (iCocycles (trivialAssociatorCoefficients G P) 3)).mp inferInstance
  rw [map_add, iCocycles_mk, iCocycles_mk, iCocycles_mk]
  rfl

namespace TensorReassociation.GradedStructure
section
variable {k : Type*} [Field k] {G : Type*} [Group G] {C : Type*}
    [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
    {D : A.GradedStructure k G} {j l r : G → G → G → kˣ} {q p : G → G → kˣ}

/-- The identity tensorator intertwines any rescaled associator with itself. -/
theorem Intertwines.refl (D : A.GradedStructure k G) (j : G → G → G → kˣ) :
    D.Intertwines j j 1 := by
  rw [D.intertwines_iff, isAssociatorGauge_iff_mul, map_one, mul_one]

/-- Inverting all components of a scalar tensorator reverses the comparison. -/
theorem Intertwines.symm (h : D.Intertwines j l q) : D.Intertwines l j q⁻¹ := by
  rw [D.intertwines_iff, isAssociatorGauge_iff_mul] at h ⊢
  rw [h, map_inv, mul_inv_cancel_right]

/-- Scalar tensorators compose by pointwise multiplication of two-cochains. -/
theorem Intertwines.trans (h : D.Intertwines j l q) (h' : D.Intertwines l r p) :
    D.Intertwines j r (q*p) := by
  rw [D.intertwines_iff, isAssociatorGauge_iff_mul] at h h' ⊢
  rw [h, h', map_mul, mul_assoc, mul_comm (associatorDifferential p)]

namespace Correction

/-- Equivalence via scalar tensorators. This makes sense without any
base correction or any prior choice of a scalar defect. -/
def isomorphism (D : A.GradedStructure k G) : Setoid D.Correction where
  r j l := ∃ q, D.Intertwines j.val l.val q
  iseqv := {
    refl j := ⟨1, Intertwines.refl D j.val⟩
    symm := fun ⟨q,h⟩ => ⟨q⁻¹, h.symm⟩
    trans := fun ⟨q,h⟩ ⟨p,h'⟩ => ⟨q*p, h.trans h'⟩ }

/-- The moduli set of corrections with the graded bifunctor fixed. -/
abbrev Classes (D : A.GradedStructure k G) := Quotient (isomorphism D)

theorem mk_eq_iff (j l : D.Correction) :
    Quotient.mk (isomorphism D) j = Quotient.mk (isomorphism D) l ↔
      ∃ q, D.Intertwines j.val l.val q :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Undoing a successful correction exhibits the original scalar defect
as `δ(j⁻¹)`. Thus a correction alone suffices to define the torsor. -/
theorem hasDefect (j : D.Correction) : D.HasDefect (fourCoboundary j.val⁻¹) := by
  have h : (D.rescaled j.val).HasDefect 1 := by
    intro W X Y Z
    simpa using j.property Z W X Y
  intro W X Y Z
  simpa [rescale, rescaled, smul_smul] using h.rescale j.val⁻¹ W X Y Z

/-- Multiplying a correction by a cocycle changes the actual associator
by the scalar `z(x,y,z)` and preserves every pentagon. -/
def twist (j : D.Correction) {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) : D.Correction :=
  ⟨j.val * z, (j.hasDefect.correction_mul_iff j.property z).mpr hz⟩

end Correction
end

variable {k G : Type u} [Field k] [Group G] {C : Type*}
    [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
    {D : A.GradedStructure k G}

namespace Correction
variable (j : D.Correction)

/-- The coordinate of `l` with origin `j` is the class of the cocycle `l/j`. -/
abbrev coordinate (l : D.Correction) : groupCohomology (trivialAssociatorCoefficients G kˣ) 3 :=
  j.hasDefect.coordinate j l

theorem coordinate_add (l r : D.Correction) :
    j.coordinate l + l.coordinate r = j.coordinate r := by
  symm
  apply IsAssociatorCocycle.cohomologyClass_mul
  rw [mul_comm, div_mul_div_cancel]

@[simp] theorem coordinate_self : j.coordinate j = 0 :=
  add_left_cancel ((j.coordinate_add j j).trans (add_zero _).symm)

theorem coordinate_twist {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    j.coordinate (j.twist hz) = hz.cohomologyClass := by
  apply (IsAssociatorCocycle.cohomologyClass_eq_iff _ hz).mpr
  exact ⟨1, fun a b c => by simp [twist, associatorCoboundary]⟩

/-- Choosing a correction identifies the quotient by actual tensorators with `H³(G,kˣ)`. -/
def classification : Classes D ≃ groupCohomology (trivialAssociatorCoefficients G kˣ) 3 :=
  (Quotient.congr (Equiv.refl D.Correction)
    (show ∀ x y, (isomorphism D).r x y ↔ (Setoid.ker (j.hasDefect.coordinate j)).r x y from
      fun x y => (j.hasDefect.coordinate_eq_iff j x y).symm)).trans (j.hasDefect.correctionEquiv j)

@[simp] theorem classification_mk (l : D.Correction) :
    j.classification (Quotient.mk (isomorphism D) l) = j.coordinate l := rfl

/-- The coordinate isomorphism depends only on the class of its origin. -/
theorem classification_eq (l : D.Correction) (e : ∃ q, D.Intertwines j.val l.val q) :
    j.classification = l.classification := by
  apply Equiv.ext
  intro x
  induction x using Quotient.inductionOn with
  | _ r =>
    have z : j.coordinate l = 0 :=
      ((j.hasDefect.coordinate_eq_iff j j l).mpr e).symm.trans j.coordinate_self
    rw [classification_mk, classification_mk, ← j.coordinate_add l r, z, zero_add]

/-- Coordinate isomorphism with an arbitrary class as origin. -/
def chart (x : Classes D) : Classes D ≃ groupCohomology (trivialAssociatorCoefficients G kˣ) 3 :=
  Quotient.liftOn x classification (fun j l e => j.classification_eq l e)

@[simp] theorem chart_mk :
    chart (Quotient.mk (isomorphism D) j) = j.classification := rfl

/-- Changing origins translates the coordinates by the class of the intervening ratio. -/
theorem chart_add (x y z : Classes D) :
    chart x y + chart y z = chart x z := by
  induction x using Quotient.inductionOn with
  | _ j =>
    induction y using Quotient.inductionOn with
    | _ l =>
      induction z using Quotient.inductionOn with
      | _ r => exact j.coordinate_add l r

@[simp] theorem chart_self (x : Classes D) : chart x x = 0 :=
  add_left_cancel ((chart_add x x x).trans (add_zero _).symm)

/-- The intrinsic torsor of corrections. The witness `j` supplies only
nonemptiness. Each action `ξ +ᵥ x` uses the coordinate chart at `x` itself. -/
@[instance_reducible] def torsor :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients G kˣ) 3) (Classes D) where
  nonempty := ⟨Quotient.mk _ j⟩
  vadd ξ x := (chart x).symm ξ
  vsub x y := chart y x
  zero_vadd x := by
    change (chart x).symm 0 = x
    exact (chart x).symm_apply_eq.mpr (chart_self x).symm
  add_vadd ξ η x := by
    change (chart x).symm (ξ + η) = (chart ((chart x).symm η)).symm ξ
    apply (chart x).injective
    rw [Equiv.apply_symm_apply, ← chart_add x ((chart x).symm η),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, add_comm]
  vsub_vadd' x y := (chart y).symm_apply_apply x
  vadd_vsub' ξ x := (chart x).apply_symm_apply ξ

/-- The same action and subtraction result from any witness of nonemptiness. -/
theorem torsor_eq (l : D.Correction) : j.torsor = l.torsor := rfl

/-- The difference `[r] -ᵥ [l]` is the cohomology class of `r/l`. -/
theorem vsub_mk (r l : D.Correction) :
    letI := j.torsor
    Quotient.mk (isomorphism D) r -ᵥ Quotient.mk (isomorphism D) l = l.coordinate r := rfl

/-- Twisting the actual associator by a three-cocycle induces the
cohomology action `[z] +ᵥ [l] = [l*z]`. -/
theorem vadd_mk (l : D.Correction) {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    letI := j.torsor
    hz.cohomologyClass +ᵥ Quotient.mk (isomorphism D) l =
      Quotient.mk (isomorphism D) (l.twist hz) :=
  l.classification.symm_apply_eq.mpr (l.coordinate_twist hz).symm

end Correction

namespace HasDefect
variable {ω : G → G → G → G → kˣ} (h : D.HasDefect ω)

/-- Vanishing of the fourth obstruction is equivalent to the existence
of a successful correction before quotienting by scalar tensorators. -/
theorem nonempty_correction_iff : Nonempty D.Correction ↔ h.obstruction₄ = 0 := by
  rw [h.obstruction₄_eq_zero_iff]
  exact ⟨fun ⟨j⟩ => ⟨j.val,j.property⟩, fun ⟨j,hj⟩ => ⟨⟨j,hj⟩⟩⟩

/-- If `O₄ = 0`, the quotient of corrections by scalar tensorators is
an `H³(G,kˣ)` torsor. Its structure is independent of the selected witness. -/
@[instance_reducible] def correctionTorsor (vanish : h.obstruction₄ = 0) :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients G kˣ) 3) (Correction.Classes D) :=
  (Classical.choice (h.nonempty_correction_iff.mpr vanish)).torsor

end HasDefect
end TensorReassociation.GradedStructure
end CatLib
