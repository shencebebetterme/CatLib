/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:31:21 +08:00
-/
module

public import CatLib.CategoryTheory.Groupoid.Comparison
public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives
public import CatLib.FusionCategory.BraidedAutIndex
public import CatLib.FusionCategory.Center.IdentityAut
public import CatLib.TensorCategory.Center.NondegeneratePicard
public import CatLib.TensorCategory.Center.PicardAutomorphisms
public import CatLib.TensorCategory.Center.PicardUnit

/-! # The Picard groupoid of a nondegenerate braided fusion category

The positive Picard boundary is bijective on components. Negative induction
and monodromy identify the two automorphism groups at each representative.
These comparisons give an equivalence of the actual groupoids. We use
the regular module and relative Deligne products as tensor representatives.

See Davydov and Nikshych, *The Picard crossed module of a braided tensor
category*, and quantum-topology R1131 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory
universe u v
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type v) [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C)

/-- The equivalence of vertex groups used in the comparison. -/
def boundaryAut (M : PicardModule k C) (F : BraidedAut k C) : Aut M ≃* Aut F :=
  M.autEquiv.trans (BraidedAut.index nd F).symm

/-- The positive boundary lifts from classes to an equivalence of groupoids.
Its arrows are classes of module equivalences on the source and monoidal
natural isomorphisms on the target. -/
theorem exists_boundaryEquivalence :
    ∃ e : PicardModule k C ≌ BraidedAut k C,
      (∀ M, BraidedAut.cls (e.functor.obj M) = PicardClasses.nondegenerateBoundaryIso k C nd M.cls) ∧
      ∀ M (a : Aut M), BraidedAut.index nd _ (e.functor.mapAut M a) = M.autEquiv a := by
  let φ := PicardClasses.nondegenerateBoundaryIso k C nd
  choose F hF using fun M : PicardModule k C => BraidedAut.cls_surjective k C (φ M.cls)
  have eq (M N : PicardModule k C) :
      Nonempty (M ⟶ N) ↔ Nonempty (F M ⟶ F N) := by
    rw [nonempty_hom_iff, BraidedAut.nonempty_hom_iff, hF, hF, φ.injective.eq_iff]
  have surj (G : BraidedAut k C) : ∃ M, Nonempty (F M ⟶ G) := by
    obtain ⟨x,h⟩ := φ.surjective (BraidedAut.cls G)
    obtain ⟨M,rfl⟩ := Quotient.exists_rep x
    exact ⟨M, (BraidedAut.nonempty_hom_iff _ _).mpr ((hF M).trans h)⟩
  obtain ⟨e,he,ha⟩ := Groupoid.exists_equivalence_of_components F eq surj
    (fun M => boundaryAut k C nd M (F M))
  refine ⟨e, fun M => ((BraidedAut.nonempty_hom_iff _ _).mp (he M)).trans (hF M), ?_⟩
  intro M a
  obtain ⟨N, i, j, hj⟩ := ha M
  rw [← BraidedAut.index_conj nd j, ← autEquiv_conj i a]
  have h : j.conjAut (e.functor.mapAut M a) = boundaryAut k C nd N (F N)
      (Aut.autMulEquivOfIso i a) := by
    rw [← hj]
    exact Aut.ext (Iso.ext (congrArg Iso.hom (j.conjAut_apply _)))
  rw [h]
  exact (BraidedAut.index nd _).apply_symm_apply _

/-- The comparison functor with the prescribed map on classes. -/
def boundaryEquivalence : PicardModule k C ≌ BraidedAut k C :=
  (exists_boundaryEquivalence k C nd).choose

theorem boundaryEquivalence_cls (M : PicardModule k C) :
    BraidedAut.cls ((boundaryEquivalence k C nd).functor.obj M) =
      PicardClasses.nondegenerateBoundaryIso k C nd M.cls :=
  (exists_boundaryEquivalence k C nd).choose_spec.1 M

/-- An automorphism acts by the monodromy of its negative induction class. -/
theorem boundaryEquivalence_aut (M : PicardModule k C) (a : Aut M) :
    BraidedAut.index nd _ ((boundaryEquivalence k C nd).functor.mapAut M a) = M.autEquiv a :=
  (exists_boundaryEquivalence k C nd).choose_spec.2 M a

/-- Choose a tensor representative for each relative product and take the
regular module for the unit. The comparison maps exist by the multiplication
formula for the positive boundary. -/
def boundaryTensors :
    TensorRepresentatives (boundaryEquivalence k C nd).functor where
  unit := regularRepresentative k C
  tensor := product
  unitIso := asIso ((BraidedAut.nonempty_hom_iff _ _).mpr (by
    rw [BraidedAut.cls_unit, boundaryEquivalence_cls, regularRepresentative_class, map_one])).some
  tensorIso X Y := asIso ((BraidedAut.nonempty_hom_iff _ _).mpr (by
    rw [BraidedAut.cls_tensor, boundaryEquivalence_cls, boundaryEquivalence_cls,
      boundaryEquivalence_cls, product_class, map_mul])).some

/-- The monoidal groupoid with the regular module as unit and chosen
relative Deligne products on objects. -/
@[instance_reducible] def monoidal : MonoidalCategory (PicardModule k C) :=
  (boundaryTensors k C nd).monoidal

/-- The boundary comparison is strong monoidal for these representatives. -/
@[instance_reducible] def boundaryMonoidal :
    letI := monoidal k C nd
    (boundaryEquivalence k C nd).functor.Monoidal :=
  (boundaryTensors k C nd).functorMonoidal

/-- Every Picard module has a tensor inverse. -/
theorem isTensorInvertible (M : PicardModule k C) :
    letI := monoidal k C nd
    IsTensorInvertible M := by
  let := monoidal k C nd
  obtain ⟨N, h⟩ := Quotient.exists_rep (M.cls)⁻¹
  change N.cls = M.cls⁻¹ at h
  have a : (M.product N).cls = (regularRepresentative k C).cls := by
    rw [product_class, h, mul_inv_cancel, regularRepresentative_class]
  have b : (N.product M).cls = (regularRepresentative k C).cls := by
    rw [product_class, h, inv_mul_cancel, regularRepresentative_class]
  exact ⟨N, ⟨asIso ((nonempty_hom_iff _ _).mpr a).some⟩,
    ⟨asIso ((nonempty_hom_iff _ _).mpr b).some⟩⟩

/-- The Picard modules form a categorical group. -/
theorem isCategoricalGroup :
    letI := monoidal k C nd
    IsCategoricalGroup (PicardModule k C) :=
  letI := monoidal k C nd
  ⟨inferInstance, isTensorInvertible k C nd⟩

/-- Horizontal composition at the boundary acts on negative induction
classes by the positive boundary of the first module. -/
theorem autEquiv_tensor {M N : PicardModule k C} (a : Aut M) (b : Aut N) :
    letI := monoidal k C nd
    (M.product N).autEquiv (Aut.of (a.asIso ⊗ᵢ b.asIso)) =
      M.autEquiv a * BraidedAutEquivClass.invertibleAction k C
        (PicardClasses.nondegenerateBoundaryIso k C nd M.cls) (N.autEquiv b) := by
  let := monoidal k C nd
  let E := (boundaryEquivalence k C nd).functor
  let i := (boundaryTensors k C nd).tensorIso M N
  have e : E.mapAut (M.product N) (Aut.of (a.asIso ⊗ᵢ b.asIso)) =
      i.conjAut (Aut.of ((E.mapAut M a).asIso ⊗ᵢ (E.mapAut N b).asIso)) := by
    apply Aut.ext
    rw [Iso.conjAut_apply]
    apply Iso.ext
    exact E.map_preimage _
  erw [← boundaryEquivalence_aut k C nd (M.product N), e, BraidedAut.index_conj nd i,
    BraidedAut.index_tensor, boundaryEquivalence_aut, boundaryEquivalence_aut,
    boundaryEquivalence_cls]

/-- The equivalence induces the previously defined group isomorphism on
isomorphism classes. -/
theorem picard_equivalent_braidedAutGroupoid :
    letI := monoidal k C nd
    ∃ (e : PicardModule k C ≌ BraidedAut k C) (_ : e.functor.Monoidal)
      (φ : PicardClasses k C ≃* BraidedAutEquivClass k C),
      ∀ M, φ M.cls = BraidedAut.cls (e.functor.obj M) :=
  ⟨boundaryEquivalence k C nd, boundaryMonoidal k C nd,
    PicardClasses.nondegenerateBoundaryIso k C nd,
    fun M => (boundaryEquivalence_cls k C nd M).symm⟩

end CatLib.PicardModule
