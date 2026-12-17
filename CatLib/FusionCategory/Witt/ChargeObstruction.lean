/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:19:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalChargeUniqueness
public import CatLib.FusionCategory.Witt.GaloisCharge

/-! # Detecting nonpivotal fusion categories by Witt-trivial models

For nondegenerate braided factors whose only invertible object is the
unit, the monodromy isomorphism implies uniqueness of a pivotal structure.
Thus a computed spherical charge different from one excludes pivotal
structures on every realization as a center.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter
open scoped ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

variable {X Y : Model ℂ} {z w : ℂ}

/-- A nondegenerate braided model with trivial group of invertibles
and a spherical pivot of charge `z`. -/
structure SphericalChargeWithTrivialInvertibles (X : Model ℂ) (z : ℂ) : Prop where
  invertible : ∀ U : X.C, IsTensorInvertible U → Nonempty (U ≅ 𝟙_ X.C)
  spherical : ∃ p : PivotalStructure X.C, p.IsSpherical ∧ pivotalCentralCharge p = z

namespace SphericalChargeWithTrivialInvertibles

/-- No other pivotal structure exists, even after dropping sphericality. -/
theorem unique (h : SphericalChargeWithTrivialInvertibles X z) : Subsingleton (PivotalStructure X.C) :=
  subsingleton_pivotal_of_trivial_invertibles ℂ X.nd h.invertible

/-- The charge of the reversed category is the complex conjugate. -/
theorem reverse (h : SphericalChargeWithTrivialInvertibles X z) : SphericalChargeWithTrivialInvertibles X.reverse (conj z) := by
  obtain ⟨p, hp, e⟩ := h.spherical
  exact ⟨h.invertible, p, hp, (pivotalCentralCharge_reverse p).trans (congrArg conj e)⟩

/-- The unique pivot on the product is spherical and has charge `z * w`. -/
theorem tensor (h : SphericalChargeWithTrivialInvertibles X z) (g : SphericalChargeWithTrivialInvertibles Y w) :
    SphericalChargeWithTrivialInvertibles (X.tensor Y) (z * w) := by
  let := h.unique
  let := g.unique
  obtain ⟨p, hp, ep⟩ := h.spherical
  obtain ⟨q, hq, eq⟩ := g.spherical
  obtain ⟨r, hr⟩ := Model.admitsSpherical_tensor (X := X) (Y := Y) ⟨p,hp⟩ ⟨q,hq⟩
  refine ⟨(X.tensorProduct Y).trivial_invertibles h.invertible g.invertible, r, hr, ?_⟩
  rw [(X.tensorProduct Y).pivotalCentralCharge_eq_mul p q, ep, eq]

/-- Galois conjugation acts on the unique charge by the field automorphism
if it preserves the sign of the dimension root. -/
theorem conjugate (h : SphericalChargeWithTrivialInvertibles X z) (σ : ℂ ≃+* ℂ)
    (sign : (X.conjugate σ).dimRoot = σ X.dimRoot) :
    SphericalChargeWithTrivialInvertibles (X.conjugate σ) (σ z) := by
  obtain ⟨p, hp, e⟩ := h.spherical
  exact ⟨h.invertible, p, hp, (pivotalCentralCharge_conjugate σ X p sign).trans (congrArg σ e)⟩

/-- Compute the unique charge using a Witt-equivalent positive ribbon category. -/
theorem of_positive [Fintype (SimpleClass Y.C)]
    (h : classOf X = classOf Y)
    (inv : ∀ U : X.C, IsTensorInvertible U → Nonempty (U ≅ 𝟙_ X.C))
    {r : RibbonStructure X.C} {t : RibbonStructure Y.C}
    (hr : PositiveRibbon r) (ht : PositiveRibbon t) :
    SphericalChargeWithTrivialInvertibles X (multiplicativeCentralCharge t) := by
  let := SimpleClass.fintype ℂ X.C
  refine ⟨inv, r.toBraidingTwist.toPivotal, r.isSpherical, ?_⟩
  exact (pivotalCentralCharge_ribbon r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)).trans
    (charge_eq_of_class_eq h hr ht)

/-- If `z ≠ 1` then the center obstruction applies to every pivot on `X`. -/
theorem charge_ne_one (h : SphericalChargeWithTrivialInvertibles X z) (hz : z ≠ 1) (p : PivotalStructure X.C) :
    pivotalCentralCharge p ≠ 1 := by
  obtain ⟨q, _, e⟩ := h.spherical
  rw [h.unique.elim p q, e]
  exact hz

end SphericalChargeWithTrivialInvertibles

/-- The zero class admits a center realization also in the convention
`c(X,Y) = β_Y(X)` with half-braidings `V ⊗ X ≅ X ⊗ V`. -/
theorem exists_reverse_center (h : classOf X = 0) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
      letI := reverseBraiding (Center C)
      Nonempty (LinearBraidedEquivalence ℂ (Center C) X.C) := by
  have e : classOf X.reverse = 0 := by rw [reverse_class, h, neg_zero]
  obtain ⟨C, c, f, ⟨u⟩⟩ := (class_eq_zero_iff_isCenter X.reverse).mp e
  exact ⟨C, c, f, ⟨u.symm.reverse⟩⟩

end CatLib.Witt
