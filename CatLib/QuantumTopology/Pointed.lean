/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:09:53 +08:00
-/
module

public import CatLib.QuantumTopology.AbelianCohomology
public import CatLib.QuantumTopology.GradedPushforward
public import CatLib.FusionCategory.Pointed.BraidedReconstruction
public import CatLib.QuantumTopology.Fusion
public import CatLib.QuantumTopology.Braided
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.Models.GradedVec.Twist.BraidedClassification
public import CatLib.Models.GradedVec.TwistedFusion
public import Canon.TensorCat.AbelianCocycleCategory
public import Canon.TensorCat.SimpleGroup
import CatLib.QuantumTopology.VecG
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.PointedBraided.SelfBraiding.Additional
import Canon.Lemmas.TensorCat.PointedBraided.Transport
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

section Presentations
open TensorCat.VecG
variable {k G H : Type*} [Field k] [CommGroup G] [CommGroup H]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Linear k C]
    [Preadditive D] [Linear k D] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalCategory D] [BraidedCategory D]

/-- Transport a degree map between two chosen presentations, without any
finiteness or splitting assumptions on their labels. -/
theorem lift_on_presentations {v : cocycles G kˣ} {w : cocycles H kˣ}
    {x : G → C} {y : H → D}
    (A : LinearBraidedEquivalence k C (TensorCat.VecG k (matrixGrading v)))
    (B : LinearBraidedEquivalence k D (TensorCat.VecG k (matrixGrading w)))
    (s : ∀ g, Nonempty (A.equiv.functor.obj (x g) ≅ single k (matrixGrading v) g))
    (t : ∀ h, Nonempty (B.equiv.functor.obj (y h) ≅ single k (matrixGrading w) h))
    (f : G →* H) (d : ∀ g, v.val.2 g g = w.val.2 (f g) (f g)) :
    ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided), F.Faithful ∧
      (∀ g, Nonempty (F.obj (x g) ≅ y (f g))) ∧
      (F.Full ↔ Function.Injective f) ∧ (F.EssSurj ↔ Function.Surjective f) := by
  obtain ⟨P,a,l,b,m,e,_,u,v'⟩ := pushforward_on_degrees v w f d
  let T := B.symm.equiv.functor
  let F := A.equiv.functor ⋙ P ⋙ T
  have fixed (g) : Nonempty (F.obj (x g) ≅ y (f g)) :=
    ⟨T.mapIso (P.mapIso (s g).some ≪≫ (e g).some ≪≫ (t (f g)).some.symm) ≪≫
      B.equiv.unitIso.symm.app _⟩
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,fixed,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hf g h eq
    let i := F.preimageIso ((fixed g).some ≪≫ eqToIso (congrArg y eq) ≪≫ (fixed h).some.symm)
    exact single_iso_iff.mp ⟨(s g).some.symm ≪≫ A.equiv.functor.mapIso i ≪≫ (s h).some⟩
  · intro hi
    let := u.mpr hi
    infer_instance
  · intro hs
    apply v'.mp
    exact ⟨fun Y => ⟨A.equiv.functor.obj (F.objPreimage (T.obj Y)),
      ⟨T.preimageIso (F.objObjPreimageIso (T.obj Y))⟩⟩⟩
  · intro hs
    let := v'.mpr hs
    infer_instance

end Presentations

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

/-- Choose a matrix model with the given labels and the given diagonal. -/
theorem presentation_on_simples [IsAlgClosed k] {x : G → C} {q : G → kˣ}
    (hx : TensorCat.IsGroupOfSimples x) (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 _) :
    ∃ (v : cocycles G kˣ) (E : LinearBraidedEquivalence k C (TensorCat.VecG k (matrixGrading v))),
      (∀ g, Nonempty (E.equiv.functor.obj (x g) ≅ TensorCat.VecG.single k (matrixGrading v) g)) ∧
      ∀ g, v.val.2 g g = q g := by
  let := hx.2.2.2.2
  have h := TensorCat.pointedBraidedFusion_classified_by_abelianCohomology_proved k G
  obtain ⟨ζ,F,b,hF,t⟩ := h.2.1 C x (isFusion k C) hx
  let := hF.2
  exact ⟨(abelianCocycles G kˣ).symm ζ,
    { equiv := F.asEquivalence, braided := b, additive := hF.1.1, linear := hF.1.2.1 },
    t,TensorCat.IsBraidedEquivalence.diag_eq_of_fix (F := F) (ζ := ζ) hF hx hq t⟩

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

omit hx in
/-- A braided functor preserves the specified self-crossings, even if
it identifies objects of distinct degrees. -/
theorem diagonal_of_functor (f : G →* H) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    (t : ∀ g, Nonempty (F.obj (x g) ≅ y (f g))) (g : G) : r (f g) = q g := by
  let i := (t g).some
  have e := BraidedCategory.braiding_naturality i.hom i.hom
  rw [hr, TensorCat.map_braiding_self_eq_smul F (hq g), Linear.comp_smul, Linear.smul_comp,
    Category.comp_id,Category.id_comp] at e
  apply Units.ext
  apply hy.smul_id_tensor_injective (f g) (f g)
  rw [← cancel_epi (i.hom ⊗ₘ i.hom), Linear.comp_smul, Linear.comp_smul,Category.comp_id]
  exact e

/-- A form-preserving homomorphism lifts to a faithful braided functor.
It can be chosen full exactly for injective maps, and essentially
surjective exactly for surjective maps. The labels and the categories
need not share a universe. -/
theorem lift_on_simples [IsAlgClosed k] (f : G →* H) (d : ∀ g, r (f g) = q g) :
    ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided), F.Faithful ∧
      (∀ g, Nonempty (F.obj (x g) ≅ y (f g))) ∧
      (F.Full ↔ Function.Injective f) ∧ (F.EssSurj ↔ Function.Surjective f) := by
  obtain ⟨v,A,s,p⟩ := presentation_on_simples hx hq
  obtain ⟨w,B,t,z⟩ := presentation_on_simples hy hr
  exact lift_on_presentations (v := v) (w := w) A B s t f fun g => by rw [p,z,d]

theorem exists_functor_on_simples_iff [IsAlgClosed k] (f : G →* H) :
    (∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided),
      ∀ g, Nonempty (F.obj (x g) ≅ y (f g))) ↔ ∀ g, r (f g) = q g := by
  constructor
  · rintro ⟨F,a,l,b,t⟩
    exact diagonal_of_functor hy hq hr f F t
  · intro h
    obtain ⟨F,a,l,b,_,t,_⟩ := lift_on_simples hx hy hq hr f h
    exact ⟨F,a,l,b,t⟩

/-- A specified isometry lifts with the required action on simples. -/
theorem exists_equivalence_on_simples_iff [IsAlgClosed k] (e : G ≃* H) :
    (∃ E : LinearBraidedEquivalence k C D,
      ∀ g, Nonempty (E.equiv.functor.obj (x g) ≅ y (e g))) ↔ ∀ g, r (e g) = q g := by
  constructor
  · rintro ⟨E,t⟩
    exact diagonal_of_functor hy hq hr e.toMonoidHom E.equiv.functor t
  · intro h
    obtain ⟨F,a,l,b,m,t,u,v⟩ := lift_on_simples hx hy hq hr e.toMonoidHom h
    let := u.mpr e.injective
    let := v.mpr e.surjective
    let : F.IsEquivalence := {}
    exact ⟨{ equiv := F.asEquivalence, braided := b, additive := a, linear := l },t⟩

end Families

section Lines
open GradedVec TwistedGradedVec
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
variable {k G : Type u} [Field k] [CommGroup G]

theorem line_groupOfSimples [Finite G] (v : cocycles G kˣ) :
    TensorCat.IsGroupOfSimples (C := Vec v) (G := G) (line k) := by
  refine ⟨simple_line k, ?_, fun g h => ⟨tensorLines _ v.property.pentagon g h⟩,
    pointed_iff.mpr (TwistedGradedVec.pointed _ v.property.pentagon), inferInstance⟩
  intro X s
  obtain ⟨g,⟨e⟩⟩ := @line_iso_simple k _ G X s
  exact ⟨g,⟨e.symm⟩, fun a i => (simpleClassEquiv k (G := G)).injective
    (SimpleClass.of_eq_iff.mpr ⟨i.some.symm ≪≫ e.symm⟩)⟩

/-- Identify CatLib's finite-dimensional graded spaces with the upstream
model, respecting both the braiding and the chosen simple labels. The field
need not be algebraically closed, and the grading group may be infinite. -/
theorem graded_equivalence_delta (v : cocycles G kˣ) :
    letI := twistedBraiding v.property
    ∃ E : LinearBraidedEquivalence k (Vec v)
        (TensorCat.AbelianCocycleCategory k (abelianCocycles G kˣ v)),
      ∀ g, Nonempty (E.equiv.functor.obj (line k g) ≅ delta (abelianCocycles G kˣ v) g) := by
  let := twistedBraiding v.property
  let ζ := abelianCocycles G kˣ v
  let ω := groupCohomology.mulAbelianCocycles₃.toCocycle ζ
  obtain ⟨E,lin,⟨m⟩,i⟩ := gradedEquivalence ω
  let add := Functor.additive_of_preserves_binary_products E.functor
  let T : Vec v ≌ TensorCat.AbelianCocycleCategory k ζ := E
  obtain ⟨B,h⟩ := PointedFusionCategory.exists_braided_of_presentation v T
    (fun a => TensorCat.VecG.braiding_self_of_iso_single ζ (i a).some)
  refine ⟨B,fun a => ?_⟩
  rw [h]
  exact i a

/-- Realize a form-preserving homomorphism between CatLib's graded
categories, retaining control of fullness and essential surjectivity. -/
theorem lift_on_lines {H : Type u} [CommGroup H] (v : cocycles G kˣ) (w : cocycles H kˣ)
    (f : G →* H) (d : ∀ g, v.val.2 g g = w.val.2 (f g) (f g)) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    ∃ (F : Vec v ⥤ Vec w) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided), F.Faithful ∧
      (∀ g, Nonempty (F.obj (line k g) ≅ line k (f g))) ∧
      (F.Full ↔ Function.Injective f) ∧ (F.EssSurj ↔ Function.Surjective f) := by
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  obtain ⟨A,s⟩ := graded_equivalence_delta v
  obtain ⟨B,t⟩ := graded_equivalence_delta w
  exact lift_on_presentations (C := Vec v) (D := Vec w) (v := v) (w := w)
    (x := line k) (y := line k) A B s t f d

end Lines
end CatLib.QuantumTopology
