/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:09:53 +08:00
-/
module

public import CatLib.QuantumTopology.AbelianCohomology
public import CatLib.QuantumTopology.Fusion
public import CatLib.QuantumTopology.Braided
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.Models.GradedVec.Twist.BraidedClassification
public import CatLib.Models.GradedVec.TwistedFusion
public import Canon.TensorCat.AbelianCocycleCategory
public import Canon.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.TensorCat.PointedBraided.Proofs.Classification
import Canon.Lemmas.TensorCat.PointedBraided.Correspondence

/-! # Pointed braided categories with fixed simple labels (R605)

A skeletal presentation first gives a model with possibly different
associator and braiding. Equality of the self-crossings determines its
abelian cohomology class. The second equivalence in the proof corrects the
model without permuting the simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory AbelianThreeCocycle
open TensorCat.AbelianCocycleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
universe u

section Inverse
variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem invertible_iff (X : C) : TensorCat.IsInvertible X ↔ IsTensorInvertible X := by
  constructor
  · rintro ⟨Y, t, h, h'⟩
    exact isTensorInvertible_of_pairing X Y
  · rintro ⟨Y, ⟨e⟩, ⟨f⟩⟩
    exact TensorCat.IsInvertible.of_tensorIso e f

theorem pointed_iff [Limits.HasZeroMorphisms C] :
    TensorCat.IsPointed C ↔ IsPointedTensorCategory (C := C) :=
  forall_congr' fun X => forall_congr' fun _ => invertible_iff X
end Inverse

open PointedBraiding in
/-- The intrinsic labeling by units in the skeleton needs no choice of a
finite group isomorphic to the group of simples. -/
theorem units_groupOfSimples (k : Type*) [Field k] (C : Type*) [Category* C]
    [PointedFusionCategory k C] : TensorCat.IsGroupOfSimples (rep (C := C)) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have h := (inferInstance : PointedTensorCategory k C).pointed
  refine ⟨fun g => (invertible g).simple, ?_, fun g g' => ⟨pair g g'⟩,
    pointed_iff.mpr h, finiteUnits k C⟩
  intro X s
  let g := (isTensorInvertible_iff_isUnit X).mp (h X s)
  refine ⟨g.unit, toSkeleton_eq_toSkeleton_iff.mp ?_, fun a i => Units.ext ?_⟩
  · exact (toSkeleton_fromSkeleton_obj _).symm
  · exact (toSkeleton_fromSkeleton_obj a.val).symm.trans
      (toSkeleton_eq_toSkeleton_iff.mpr ⟨i.some.symm⟩)

variable {k G : Type*} [Field k] [CommGroup G]
  {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]

/-- Fix the full cocycle, not just its class, and the action on every simple. -/
theorem exists_equivalence_delta [IsAlgClosed k] [Finite G]
    (v : cocycles G kˣ) (x : G → C) (hx : TensorCat.IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (v.val.2 g g : k) • 𝟙 _) :
    ∃ E : LinearBraidedEquivalence k C
        (TensorCat.AbelianCocycleCategory k (abelianCocycles G kˣ v)),
      ∀ g, Nonempty (E.equiv.functor.obj (x g) ≅ delta (abelianCocycles G kˣ v) g) := by
  have h := TensorCat.pointedBraidedFusion_classified_by_abelianCohomology_proved k G
  obtain ⟨ζ,F,b,hF,fixF⟩ := h.2.1 C x (isFusion k C) hx
  have diag := TensorCat.IsBraidedEquivalence.diag_eq_of_fix (F := F) (ζ := ζ)
    (q := fun g => v.val.2 g g) hF hx hq fixF
  have cls := congrArg (abelianCohomology G kˣ)
    ((class_eq_iff_diagonal ((abelianCocycles G kˣ).symm ζ) v).mpr diag)
  simp only [abelianCohomology_mk, MulEquiv.apply_symm_apply] at cls
  obtain ⟨T,c,hT,fixT⟩ := (h.2.2.1 _ _).mpr cls
  let := hF.2
  let := hT.2
  let E : LinearBraidedEquivalence k C (TensorCat.AbelianCocycleCategory k ζ) :=
    { equiv := F.asEquivalence, braided := b, additive := hF.1.1, linear := hF.1.2.1 }
  let E' : LinearBraidedEquivalence k (TensorCat.AbelianCocycleCategory k ζ)
      (TensorCat.AbelianCocycleCategory k (abelianCocycles G kˣ v)) :=
    { equiv := T.asEquivalence, braided := c, additive := hT.1.1, linear := hT.1.2.1 }
  exact ⟨E.trans E', fun g => ⟨T.mapIso (fixF g).some ≪≫ (fixT g).some⟩⟩

section Families

variable {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
  {H : Type*} [CommGroup H] {x : G → C} {y : H → D} {q : G → kˣ} {r : H → kˣ}
  (hx : TensorCat.IsGroupOfSimples x) (hy : TensorCat.IsGroupOfSimples y)
  (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 _)
  (hr : ∀ h, (β_ (y h) (y h)).hom = (r h : k) • 𝟙 _)
include hx hy hq hr

/-- Compute the isometry induced by this particular equivalence. -/
theorem simple_isometry_of_equivalence (E : LinearBraidedEquivalence k C D) :
    ∃ e : G ≃* H, (∀ g, Nonempty (E.equiv.functor.obj (x g) ≅ y (e g))) ∧
      ∀ g, r (e g) = q g :=
  TensorCat.IsBraidedEquivalence.exists_mulEquiv_braiding_self (F := E.equiv.functor)
    ⟨⟨E.additive,E.linear,inferInstance,inferInstance,inferInstance⟩, inferInstance⟩ hx hy hq hr

/-- The labels, both categories and their homs can all live in different
universes. A specified isometry lifts with the required action on simples. -/
theorem exists_equivalence_on_simples_iff [IsAlgClosed k] (e : G ≃* H) :
    (∃ E : LinearBraidedEquivalence k C D,
      ∀ g, Nonempty (E.equiv.functor.obj (x g) ≅ y (e g))) ↔ ∀ g, r (e g) = q g := by
  constructor
  · rintro ⟨E,t⟩
    obtain ⟨e',t',h⟩ := simple_isometry_of_equivalence hx hy hq hr E
    intro g
    rw [hy.eq_of_iso ((t g).some.symm ≪≫ (t' g).some), h]
  · intro h
    let := isFusion k C
    let := hx.2.2.2.2
    obtain ⟨ζ,F,b,hF,t⟩ := hx.exists_isBraidedEquivalence_to_vecG (k := k)
    let v := (abelianCocycles G kˣ).symm ζ
    have diag := TensorCat.IsBraidedEquivalence.diag_eq_of_fix (F := F) (ζ := ζ)
      (q := q) hF hx hq t
    obtain ⟨E,s⟩ := exists_equivalence_delta v _ (hy.comp_mulEquiv e) fun g => by
      change (β_ (y (e g)) (y (e g))).hom = (ζ.val.2 g g : k) • 𝟙 _
      rw [hr, h, diag]
    let := hF.2
    let T : LinearBraidedEquivalence k C
        (TensorCat.AbelianCocycleCategory k (abelianCocycles G kˣ v)) :=
      { equiv := F.asEquivalence, braided := b, additive := hF.1.1, linear := hF.1.2.1 }
    exact ⟨T.trans E.symm, fun g => ⟨E.equiv.inverse.mapIso
      ((t g).some ≪≫ (s g).some.symm) ≪≫ E.equiv.unitIso.symm.app _⟩⟩

end Families

section Lines
open GradedVec TwistedGradedVec
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
variable {k G : Type u} [Field k] [CommGroup G] [Finite G]

theorem line_groupOfSimples (v : cocycles G kˣ) :
    TensorCat.IsGroupOfSimples (C := Vec v) (G := G) (line k) := by
  refine ⟨simple_line k, ?_, fun g h => ⟨tensorLines _ v.property.pentagon g h⟩,
    pointed_iff.mpr (TwistedGradedVec.pointed _ v.property.pentagon), inferInstance⟩
  intro X s
  obtain ⟨g,⟨e⟩⟩ := @line_iso_simple k _ G X s
  exact ⟨g,⟨e.symm⟩, fun a i => (simpleClassEquiv k (G := G)).injective
    (SimpleClass.of_eq_iff.mpr ⟨i.some.symm ≪≫ e.symm⟩)⟩

/-- Identify CatLib's finite-dimensional graded spaces with the upstream
model, respecting both the braiding and the chosen simple labels. -/
theorem graded_equivalence_delta [IsAlgClosed k] (v : cocycles G kˣ) :
    letI := twistedBraiding v.property
    ∃ E : LinearBraidedEquivalence k (Vec v)
        (TensorCat.AbelianCocycleCategory k (abelianCocycles G kˣ v)),
      ∀ g, Nonempty (E.equiv.functor.obj (line k g) ≅ delta (abelianCocycles G kˣ v) g) := by
  let := twistedBraiding v.property
  exact exists_equivalence_delta (C := Vec v) v (line k) (line_groupOfSimples v) (self_line v)

end Lines
end CatLib.QuantumTopology
