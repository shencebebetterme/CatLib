/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:31:34 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Isometry
public import CatLib.FusionCategory.Finiteness.BraidedClasses
public import CatLib.Models.GradedVec.Twist.PointedRibbon
import CatLib.Modular.CharacterTranslation
import CatLib.CategoryTheory.Semisimple.SimpleTransformations
import CatLib.TensorCategory.SimpleGroup.Laws

/-! # Pointed ribbon categories and isometries preserving dimensions

On a group of simple objects the ribbon dimension is a character of order
dividing two. Closing a scalar self-braiding recovers the twist as the product
of this character with the diagonal of the braiding. This character is the
extra datum needed to lift an isometry to a ribbon equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding

open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {G : Type*} [CommGroup G]
  {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  {x : G → C} (hx : TensorCategory.IsGroupOfSimples x) (r : RibbonStructure C)

include hx in
theorem dimension_sq (g : G) :
    pivotalDimension k r.toBraidingTwist.toPivotal (x g) ^ 2 = 1 := by
  let := BraidedFusionCategory.ofExisting k C
  exact ribbonDimension_sq_of_invertible r (hx.isPointed _ (hx.simple g))

/-- The ribbon dimension character on a chosen group of simple objects. -/
def dimensionSign : G →* kˣ :=
  MonoidHom.mk' (fun g => Units.mk0 (pivotalDimension k r.toBraidingTwist.toPivotal (x g))
    (fun h => by have e := dimension_sq k hx r g; rw [h,zero_pow (by decide)] at e; exact zero_ne_one e))
    fun g h => by
      apply Units.ext
      have e := congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
        (pivotalDimension_iso r.toBraidingTwist.toPivotal (hx.tensor_iso g h).some.symm)
      exact e.trans (pivotalDimension_tensor k _ _ _)

theorem dimensionSign_sq (g : G) : dimensionSign k hx r g ^ 2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact dimension_sq k hx r g

theorem dimensionSign_apply (g : G) :
    (dimensionSign k hx r g : k) = pivotalDimension k r.toBraidingTwist.toPivotal (x g) := rfl

/-- The twist is recovered from the sign and the scalar self-braiding. -/
theorem twist_of_self {q : G → kˣ} (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 _)
    (g : G) :
    r.θ.hom.app (x g) = ((dimensionSign k hx r g : k) * q g) • 𝟙 (x g) := by
  let := hx.simple g
  have h := pivotalTwist_eq_dimension_mul_self k r.toBraidingTwist.toPivotal (x g) _ (hq g)
  rw [pivotalBraidingTwist_toPivotal] at h
  exact h

variable {H : Type*} [CommGroup H] {D : Type*} [Category* D] [FusionCategory k D]
  [BraidedCategory D] {y : H → D} (hy : TensorCategory.IsGroupOfSimples y)
  (s : RibbonStructure D)

include hx in
omit [IsAlgClosed k] in
/-- Checking twist preservation on one representative of every simple suffices. -/
theorem map_twist_iff_on_simples (F : C ⥤ D) [F.Additive] :
    (∀ X, F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X)) ↔
    ∀ g, F.map (r.θ.hom.app (x g)) = s.θ.hom.app (F.obj (x g)) := by
  refine ⟨fun h g => h _, fun h X => ?_⟩
  apply Semisimple.map_ext_simple F (IsMultifusionCategory.semisimple (k := k) X)
  intro i a
  obtain ⟨g,⟨j⟩⟩ := hx.exists_iso i.rep inferInstance
  have h' (f : x g ⟶ X) :
      F.map f ≫ F.map (r.θ.hom.app X) = F.map f ≫ s.θ.hom.app (F.obj X) := by
    have nr : f ≫ r.θ.hom.app X = r.θ.hom.app (x g) ≫ f := r.θ.hom.naturality f
    rw [← F.map_comp, nr, F.map_comp, h]
    exact (s.θ.hom.naturality (F.map f)).symm
  apply (cancel_epi (F.map j.inv)).mp
  simpa only [Functor.map_comp, Category.assoc] using h' (j.inv ≫ a)

variable {q : G → kˣ} {q' : H → kˣ}
  (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 _)
  (hq' : ∀ g, (β_ (y g) (y g)).hom = (q' g : k) • 𝟙 _)
include hx hy hq hq'

/-- Classification of the underlying braided categories with arbitrary
groups of simple labels, before the dimension signs are specified. -/
theorem braided_equivalent_iff_simple_isometry :
    Nonempty (LinearBraidedEquivalence k C D) ↔ ∃ e : G ≃* H, ∀ g, q' (e g) = q g := by
  constructor
  · rintro ⟨E⟩
    obtain ⟨e,_,h⟩ := simple_isometry_of_equivalence hx hy hq hq' E
    exact ⟨e,h⟩
  · rintro ⟨e,h⟩
    exact ((exists_equivalence_on_simples_iff hx hy hq hq' e).mpr h).nonempty

/-- A lift of an isometry preserves the twists precisely when it preserves
the dimension characters. -/
theorem map_twist_iff_sign (e : G ≃* H) (eq : ∀ g, q' (e g) = q g)
    (E : LinearBraidedEquivalence k C D)
    (he : ∀ g, Nonempty (E.equiv.functor.obj (x g) ≅ y (e g))) :
    (∀ X, E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X)) ↔
    ∀ g, dimensionSign k hy s (e g) = dimensionSign k hx r g := by
  rw [map_twist_iff_on_simples k hx r s]
  refine forall_congr' fun g => ?_
  let i := (he g).some
  let := hy.simple (e g)
  let := Simple.of_iso i
  have ht : s.θ.hom.app (E.equiv.functor.obj (x g)) =
      ((dimensionSign k hy s (e g) : k) * q g) • 𝟙 (E.equiv.functor.obj (x g)) := by
    apply (cancel_mono i.hom).mp
    have ni : i.hom ≫ s.θ.hom.app (y (e g)) = s.θ.hom.app (E.equiv.functor.obj (x g)) ≫ i.hom :=
      s.θ.hom.naturality i.hom
    rw [← ni, twist_of_self k hy s hq', eq]
    erw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  have sm (a : k) : E.equiv.functor.map (a • 𝟙 (x g)) =
      a • 𝟙 (E.equiv.functor.obj (x g)) := by
    rw [E.equiv.functor.map_smul, E.equiv.functor.map_id]
  rw [twist_of_self k hx r hq, ht]
  erw [sm]
  constructor
  · intro h
    apply Units.ext
    exact (mul_right_cancel₀ (q g).ne_zero (smul_left_injective k
      (id_nonzero (E.equiv.functor.obj (x g))) h)).symm
  · intro h
    rw [h]

/-- Classification of pointed ribbon categories, in arbitrary groups of labels
and without any positivity requirement on dimensions. -/
theorem ribbon_equivalent_iff_isometry :
    RibbonStructure.EquivalentOver k r s ↔
    ∃ e : G ≃* H, (∀ g, q' (e g) = q g) ∧
      ∀ g, dimensionSign k hy s (e g) = dimensionSign k hx r g := by
  constructor
  · rintro ⟨E,t⟩
    obtain ⟨e,h,eq⟩ := simple_isometry_of_equivalence hx hy hq hq' E
    exact ⟨e,eq,(map_twist_iff_sign k hx r hy s hq hq' e eq E h).mp t⟩
  · rintro ⟨e,eq,d⟩
    obtain ⟨E,h⟩ := (exists_equivalence_on_simples_iff hx hy hq hq' e).mpr eq
    exact ⟨E,(map_twist_iff_sign k hx r hy s hq hq' e eq E h).mpr d⟩

end CatLib.PointedBraiding
