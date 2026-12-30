/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:12:21 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.SVecGroup
public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryCount
public import CatLib.FusionCategory.Fermionic.RelativeAction

/-!
# The relative product on unitary modular extensions

Given a unitary extension of a slightly degenerate category, its marking
provides a Hilbert model of the base. This suffices for the relative action,
which is independent of the marking of the Müger center by super vector
spaces. The action describes actual diagonal condensations, with every
representative of the output class allowed.

Lan–Kong–Wen, Theorems 1.1, 4.26 and 5.4. The formulation follows quantum-topology
4934c65, R0492, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section

namespace CatLib.TensorCategory
open CategoryTheory FusionCategory MinimalExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B : Type*} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B]

/-- The product on unitary representatives is diagonal condensation of their fermions. -/
abbrev IsProductOverSVec (A : ModularExtension B) (G : ModularExtension (SVec ℂ))
    (R : ModularExtension B) : Prop :=
  IsRelativeProductOverSVec A.toMinimal.ι G.toMinimal.ι R.ι

variable [AdmitsFusion ℂ B] (s : SuperCenter ℂ B)

/-- Any marking of the Müger center gives the same product relation.
An isomorphism of the two images of the odd line suffices. -/
theorem MinimalExtension.productEquiv_cls_iff_overSVec (A : MinimalExtension B)
    (G : MinimalExtension (SVec ℂ)) (R : MinimalExtension B) :
    productEquiv s A.cls G.cls = R.cls ↔ IsRelativeProductOverSVec A.ι G.ι R.ι := by
  rw [productEquiv_cls_iff, ← isDiagonalCondensation_iff_isRelativeProduct.{_,_,0}
    s.isBraidedFusionOver A.isMinimalExtension G.isMinimalExtension]
  have := s.ff.full
  have := s.ff.faithful
  constructor
  · exact fun h => ⟨s.F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      s.essImage_eq.symm, h⟩
  · rintro ⟨η, _, _, _, _, _, hη, h⟩
    obtain ⟨t⟩ := SVec.nonempty_obj_fermion_iso_of_essImage_eq_essImage η s.F
      (hη.symm.trans s.essImage_eq.symm)
    exact h.of_obj_iso t

namespace Mext

instance : CommGroup (Mext (SVec ℂ)) := equivMinimalSVec.commGroup

/-- Forgetting unitarity identifies the group laws. -/
def forgetEquiv : Mext (SVec ℂ) ≃* MinimalMext (SVec ℂ) := equivMinimalSVec.mulEquiv

/-- The unitary extension group is cyclic of order sixteen. -/
def cyclicEquiv : Mext (SVec ℂ) ≃* Multiplicative (ZMod 16) :=
  forgetEquiv.trans MinimalExtension.cyclicEquiv

/-- The class of the center with its positive section is the neutral element. -/
theorem cls_eq_one_iff (A : ModularExtension (SVec ℂ)) :
    A.cls = 1 ↔ LinearBraidedEquivalence.Over ℂ (Center.ofBraided (SVec ℂ)) A.ι := by
  rw [← forgetEquiv.injective.eq_iff, map_one]
  exact MinimalExtension.cls_eq_one_iff A.toMinimal

/-- The group law recognizes every choice of representatives in a diagonal condensation. -/
theorem mul_eq_iff (A G R : ModularExtension (SVec ℂ)) :
    A.cls * G.cls = R.cls ↔ IsProductOverSVec A G R := by
  rw [← forgetEquiv.injective.eq_iff, map_mul]
  exact productEquiv_cls_iff_overSVec (MugerCenterEmbedding.id ℂ (SVec ℂ))
    A.toMinimal G.toMinimal R.toMinimal

/-- There is always a unitary representative of the relative product. -/
theorem exists_product (A G : ModularExtension (SVec ℂ)) :
    ∃ R : ModularExtension (SVec ℂ), IsProductOverSVec A G R := by
  obtain ⟨R, e⟩ := Quotient.exists_rep (A.cls * G.cls)
  exact ⟨R, (mul_eq_iff A G R).mp e.symm⟩

/-- A single unitary extension supplies all lifts needed for its orbit.
The base is allowed to have no specified dagger. -/
def orbit (x : Mext B) : Mext (SVec ℂ) ≃ Mext B :=
  equivMinimalSVec.trans ((productEquiv s (forget x)).trans
    (forgetEquivOfModel ⟨s⟩ ((nonempty_iff (B := B) ⟨s⟩).mp ⟨x⟩)).symm)

theorem forget_orbit (x : Mext B) (g : Mext (SVec ℂ)) :
    forget (orbit s x g) = productEquiv s (forget x) (forgetEquiv g) :=
  (forgetEquivOfModel ⟨s⟩ ((nonempty_iff (B := B) ⟨s⟩).mp ⟨x⟩)).apply_symm_apply _

/-- The action of the group of modular extensions of the symmetric center. -/
@[instance_reducible] def relativeAction (s : SuperCenter ℂ B) :
    MulAction (Mext (SVec ℂ)) (Mext B) where
  smul g x := orbit s x g
  one_smul x := by
    change orbit s x 1 = x
    apply forget_injective
    rw [forget_orbit, map_one, productEquiv_one]
  mul_smul g h x := by
    change orbit s x (g * h) = orbit s (orbit s x h) g
    apply forget_injective
    rw [forget_orbit, map_mul, productEquiv_mul, forget_orbit, forget_orbit]

/-- The action computes the product for exactly the specified three extensions. -/
theorem smul_eq_iff (A : ModularExtension B) (G : ModularExtension (SVec ℂ))
    (R : ModularExtension B) :
    letI := relativeAction s
    G.cls • A.cls = R.cls ↔ IsProductOverSVec A G R := by
  change orbit s A.cls G.cls = R.cls ↔ _
  rw [← forget_injective.eq_iff, forget_orbit]
  exact productEquiv_cls_iff_overSVec s A.toMinimal G.toMinimal R.toMinimal

/-- Every pair has a unitary relative product, even for a large base. -/
theorem exists_product_overSVec (s : SuperCenter ℂ B) (A : ModularExtension B)
    (G : ModularExtension (SVec ℂ)) :
    ∃ R : ModularExtension B, IsProductOverSVec A G R := by
  obtain ⟨R, e⟩ := Quotient.exists_rep (orbit s A.cls G.cls)
  exact ⟨R, (smul_eq_iff s A G R).mp e.symm⟩

/-- Any two unitary marked classes differ by a unique group element. -/
theorem existsUnique_smul_eq (x y : Mext B) :
    letI := relativeAction s
    ∃! g : Mext (SVec ℂ), g • x = y :=
  ⟨(orbit s x).symm y, (orbit s x).apply_symm_apply y,
    fun _ h => (orbit s x).injective (h.trans ((orbit s x).apply_symm_apply y).symm)⟩

/-- The action does not depend on the identification of the Müger center with `sVec`. -/
theorem orbit_eq (s' : SuperCenter ℂ B) (x : Mext B) (g : Mext (SVec ℂ)) :
    orbit s x g = orbit s' x g := by
  refine Quotient.inductionOn₂ x g ?_
  intro A G
  obtain ⟨R,h⟩ := exists_product_overSVec s A G
  exact ((smul_eq_iff s A G R).mpr h).trans ((smul_eq_iff s' A G R).mpr h).symm

end Mext
end CatLib.TensorCategory
