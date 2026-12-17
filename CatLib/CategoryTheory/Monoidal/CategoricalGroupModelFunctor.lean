/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:57:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CategoricalGroupModel

/-!
# Functors between skeletal categorical groups

The corrected EGNO 2.11.5 allows simultaneous changes of the group
and of the coefficient module. We give the strong monoidal construction
for equivariant homomorphisms, and specialize to isomorphisms to obtain
the forward construction in the classification.
-/

@[expose] public section
noncomputable section
namespace CatLib
namespace CategoricalGroupModel
open CategoryTheory MonoidalCategory

variable {G H A B : Type*} [Group G] [Group H] [CommGroup A] [CommGroup B]
    {ρ : G →* MulAut A} {σ : H →* MulAut B} {ω : G → G → G → A} {η : H → H → H → B}
    (hω : IsTwistedThreeCocycle ρ ω) (hη : IsTwistedThreeCocycle σ η)
    (f : G →* H) (φ : A →* B) (compat : ∀ g a, φ (ρ g a) = σ (f g) (φ a))
    {j : G → G → B} (hj : ∀ a b c, φ (ω a b c) =
      η (f a) (f b) (f c) * twistedCoboundary (σ.comp f) j a b c)

section Scalars
include hj

/-- The gauge equation is the scalar associativity diagram. -/
theorem gauge_coherence (a b c : G) :
    j a b * j (a*b) c * φ (ω a b c) =
      η (f a) (f b) (f c) * σ (f a) (j b c) * j a (b*c) := by
  have e := hj a b c
  rw [twistedCoboundary, MonoidHom.comp_apply, ← mul_div_assoc, eq_div_iff_mul_eq'] at e
  calc
    _ = φ (ω a b c) * (j (a*b) c * j a b) := by ac_rfl
    _ = _ := e.trans (by ac_rfl)

/-- The gauge determines the unit comparison even without normalization. -/
theorem gauge_left_unit (a : G) :
    (η 1 1 (f a))⁻¹ = (j 1 1)⁻¹ * j 1 a * (φ (ω 1 1 a))⁻¹ := by
  have e := hj 1 1 a
  simp only [twistedCoboundary, map_one, MulAut.one_apply,
    one_mul, mul_div_mul_left_eq_div] at e
  rw [← div_eq_inv_mul, e, mul_inv_rev, mul_inv_cancel_left]

/-- Right unitality uses the target action on the unit comparison. -/
theorem gauge_right_unit (a : G) :
    η (f a) 1 1 = σ (f a) ((j 1 1)⁻¹) * j a 1 * φ (ω a 1 1) := by
  have e := hj a 1 1
  simp only [twistedCoboundary, MonoidHom.comp_apply, map_one, mul_one,
    mul_div_mul_right_eq_div] at e
  rw [map_inv, ← div_eq_inv_mul, e, mul_left_comm, div_mul_div_cancel]
  simp

end Scalars

/-- The strong monoidal functor associated to an equivariant pair and a
two-cochain comparing the transported associators. -/
def gaugeCoreMonoidal : (functor hω hη f φ).CoreMonoidal where
  εIso := scalarIso (CategoricalGroupModel.ext (map_one f).symm) (j 1 1)⁻¹
  μIso X Y := scalarIso (CategoricalGroupModel.ext (map_mul f X.degree Y.degree).symm)
    (j X.degree Y.degree)
  μIso_hom_natural_left p X := by
    apply Hom.ext
    simp only [scalar_comp, scalar_whiskerRight, functor_map_scalar, scalarIso_hom, p.eq, mul_comm]
  μIso_hom_natural_right X p := by
    apply Hom.ext
    simp only [scalar_comp, scalar_whiskerLeft, functor_obj_degree, functor_map_scalar,
      scalarIso_hom, compat, p.eq, mul_comm]
  associativity X Y Z := by
    apply Hom.ext
    simpa [mul_assoc] using gauge_coherence f φ hj X.degree Y.degree Z.degree
  left_unitality X := by
    apply Hom.ext
    simpa [mul_assoc] using gauge_left_unit f φ hj X.degree
  right_unitality X := by
    apply Hom.ext
    simpa [mul_assoc] using gauge_right_unit f φ hj X.degree

@[simp] theorem gaugeCoreMonoidal_μIso_scalar (X Y : CategoricalGroupModel ρ ω hω) :
    ((gaugeCoreMonoidal hω hη f φ compat hj).μIso X Y).hom.scalar = j X.degree Y.degree := rfl

@[simp] theorem gaugeCoreMonoidal_εIso_scalar :
    (gaugeCoreMonoidal hω hη f φ compat hj).εIso.hom.scalar = (j 1 1)⁻¹ := rfl

/-- The monoidal equivalence constructed from the compatible isomorphisms
and the specified witness of the cohomology equality in EGNO 2.11.5. -/
@[instance_reducible] def monoidalEquivalence (f : G ≃* H) (φ : A ≃* B)
    (compat : ∀ g a, φ (ρ g a) = σ (f g) (φ a))
    (hj : ∀ a b c, φ (ω a b c) =
      η (f a) (f b) (f c) * twistedCoboundary (σ.comp f.toMonoidHom) j a b c) :
    (equivalence hω hη f φ).functor.Monoidal :=
  (gaugeCoreMonoidal hω hη f.toMonoidHom φ.toMonoidHom compat hj).toMonoidal

end CategoricalGroupModel
end CatLib
