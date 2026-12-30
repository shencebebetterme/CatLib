/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:34:00 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.FusionCategory.Pointed.EtalePresentation
public import CatLib.FusionCategory.Pointed.EtaleSupport
public import CatLib.FusionCategory.Pointed.Isometry
public import Mathlib.Algebra.Group.Shrink

/-! # Classification of connected étale algebras in pointed categories

Support identifies the embedding order on connected étale algebras with
inclusion of isotropic subgroups of the intrinsic group of invertible
classes. The scalar field, objects, and morphisms can live in different
universes. No nondegeneracy or pivotal structure is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u

section Pointed
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C]

namespace PointedBraiding

/-- A cocycle presentation with the chosen intrinsic simple labels. -/
theorem exists_labelled_presentation (k : Type u) [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [PointedFusionCategory k C] [BraidedCategory C] :
    letI := finiteUnits k C
    ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G) (v : cocycles G kˣ)
      (e : G ≃* (Skeleton C)ˣ),
      letI := GradedVec.twistedBraiding v.property
      ∃ E : LinearBraidedEquivalence k C (Vec v),
        (∀ g, Nonempty (E.equiv.functor.obj (rep (e g)) ≅ GradedVec.line k g)) ∧
        ∀ g, (fusionForm k C).q (e g) = v.val.2 g g := by
  let := finiteUnits k C
  let G := Shrink.{u} (Skeleton C)ˣ
  let e : G ≃* (Skeleton C)ˣ := Shrink.mulEquiv
  let : Finite G := Finite.of_equiv _ e.symm.toEquiv
  obtain ⟨v,d⟩ := exists_cocycle (pullForm e.toMonoidHom (fusionForm k C).toQuadraticForm)
  let := GradedVec.twistedBraiding v.property
  have eq (g : G) : (fusionForm k C).q (e g) = v.val.2 g g := (d g).symm
  obtain ⟨E,l⟩ := (exists_equivalence_on_lines_iff v e).mpr eq
  exact ⟨G,inferInstance,inferInstance,v,e,E,l,eq⟩

omit [IsAlgClosed k] in
/-- Multiplicity one on the support computes the fibres in any labelled
graded presentation, including for an algebra obtained by the inverse functor. -/
theorem etale_fibre {G : Type u} [CommGroup G] [Finite G] (v : cocycles G kˣ)
    (e : G ≃* (Skeleton C)ˣ) {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    letI := GradedVec.twistedBraiding v.property
    ∀ (E : LinearBraidedEquivalence k C (Vec v)),
      (∀ g, Nonempty (E.equiv.functor.obj (rep (e g)) ≅ GradedVec.line k g)) →
      ∀ {X : Vec v}, (E.equiv.functor.obj A ≅ X) → ∀ g : G,
        Module.finrank k (X.obj.obj ⟨g⟩) =
          if g ∈ ha.invertibleSupport.comap e.toMonoidHom then 1 else 0 := by
  let := GradedVec.twistedBraiding v.property
  intro E l X i g
  let f := LinearEquiv.ofBijective
    (E.equiv.functor.mapLinearMap k (X := rep (e g)) (Y := A))
    (E.equiv.fullyFaithfulFunctor.map_bijective _ _)
  let d := Linear.homCongr k (l g).some i
  exact ((f.trans d).trans (GradedVec.fromLineLinearEquiv X g)).finrank_eq.symm.trans
    (ha.finrank_invertibleSupport (e g))

end PointedBraiding

namespace IsConnectedEtaleAlgebraObject
variable {A B : C} [MonObj A] [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)

/-- Support inclusion exactly detects algebra embeddings. -/
theorem le_iff_invertibleSupport_le :
    CondensableAlgebraClass.of ha ≤ CondensableAlgebraClass.of hb ↔
      ha.invertibleSupport ≤ hb.invertibleSupport := by
  refine ⟨ha.invertibleSupport_mono hb, fun le => ?_⟩
  let := finiteUnits k C
  obtain ⟨G,group,finite,v,e,E,l,_⟩ := exists_labelled_presentation k C
  let := GradedVec.twistedBraiding v.property
  apply E.condensableClasses.le_iff_le.mp
  rw [E.condensableClasses_of, E.condensableClasses_of]
  exact GradedVec.SubgroupAlgebra.etale_le v _ _
    (etale_fibre v e ha E l (Iso.refl _)) (etale_fibre v e hb E l (Iso.refl _))
    (Subgroup.comap_mono le)

/-- Algebra isomorphism is detected by equality of the underlying supports. -/
theorem iso_iff_invertibleSupport_eq :
    Nonempty (Mon.mk A ≅ Mon.mk B) ↔ ha.invertibleSupport = hb.invertibleSupport := by
  rw [← CondensableAlgebraClass.of_eq_of_iff ha hb, le_antisymm_iff, le_antisymm_iff,
    ha.le_iff_invertibleSupport_le hb, hb.le_iff_invertibleSupport_le ha]

end IsConnectedEtaleAlgebraObject

theorem PointedBraiding.exists_etale_iff (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [PointedFusionCategory k C] [BraidedCategory C]
    (H : Subgroup (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (fusionForm k C).IsIsotropic H ↔
      ∃ (A : C) (_ : MonObj A) (ha : IsConnectedEtaleAlgebraObject k A), ha.invertibleSupport = H := by
  let := finiteUnits k C
  constructor
  · intro h
    obtain ⟨G,group,finite,v,e,E,l,d⟩ := exists_labelled_presentation k C
    let := GradedVec.twistedBraiding v.property
    let K := H.comap e.toMonoidHom
    have diag (g : K) : v.val.2 g g = 1 := (d g).symm.trans (h _ g.property)
    obtain ⟨X,m,hx,dim⟩ := GradedVec.SubgroupAlgebra.realize_etale v diag
    have ha := hx.map E.symm.equiv.functor E.symm.equiv.fullyFaithfulFunctor
    refine ⟨_,_,ha,?_⟩
    ext x
    obtain ⟨g,rfl⟩ := e.surjective x
    have p := (etale_fibre v e ha E l (E.equiv.counitIso.app X) g).symm.trans (dim g)
    simp only [K, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom] at p
    simpa using congrArg (fun n : ℕ => n = 1) p
  · rintro ⟨A,m,ha,rfl⟩
    exact ha.invertibleSupport_isIsotropic

end Pointed

namespace CondensableAlgebraClass

section Support
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

/-- The support of an algebra class, with its proof of isotropy. -/
def support :
    letI := finiteUnits k C
    CondensableAlgebraClass k C → (fusionForm k C).IsotropicSubgroups := by
  let := finiteUnits k C
  refine Quotient.lift (fun A : (condensableAlgebras k C).FullSubcategory =>
    let h : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    (⟨h.invertibleSupport,h.invertibleSupport_isIsotropic⟩ :
      (fusionForm k C).IsotropicSubgroups)) ?_
  rintro A B ⟨e⟩
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
  have eq : of ha = of hb := (of_eq_of_iff ha hb).mpr
    ⟨(condensableAlgebras k C).ι.mapIso e⟩
  exact Subtype.ext (le_antisymm
    (ha.invertibleSupport_mono hb eq.le) (hb.invertibleSupport_mono ha eq.ge))

@[simp] theorem support_of {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    letI := finiteUnits k C
    (support (of ha)).val = ha.invertibleSupport := rfl

theorem support_mono :
    letI := finiteUnits k C
    Monotone (support (k := k) (C := C)) := by
  let := finiteUnits k C
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro A B
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
  exact ha.invertibleSupport_mono hb

end Support

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C]

theorem le_iff_support_le (x y : CondensableAlgebraClass k C) :
    letI := finiteUnits k C
    x ≤ y ↔ support x ≤ support y := by
  let := finiteUnits k C
  refine Quotient.inductionOn₂ x y ?_
  intro A B
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
  exact ha.le_iff_invertibleSupport_le hb

variable [CharZero k]

/-- The classification as an order isomorphism. The inverse chooses a
multiplication only up to algebra isomorphism. -/
def supportOrderIso :
    letI := finiteUnits k C
    CondensableAlgebraClass k C ≃o (fusionForm k C).IsotropicSubgroups := by
  let := finiteUnits k C
  have bij : Function.Bijective (support (k := k) (C := C)) := by
    constructor
    · intro x y eq
      exact le_antisymm ((le_iff_support_le x y).mpr eq.le) ((le_iff_support_le y x).mpr eq.ge)
    · rintro ⟨H,hH⟩
      obtain ⟨A,m,ha,eq⟩ := (exists_etale_iff k H).mp hH
      exact ⟨of ha,Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective support bij, fun {x y} => (le_iff_support_le x y).symm⟩

@[simp] theorem supportOrderIso_of {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    letI := finiteUnits k C
    (supportOrderIso (of ha)).val = ha.invertibleSupport := rfl

/-- Existence, recognition and uniqueness on representatives in CatLib's
common classification API. -/
theorem classifiedBy_support :
    letI := finiteUnits k C
    ClassifiedBy (isIsomorphicSetoid (condensableAlgebras k C).FullSubcategory)
      (fun A => (support (ThinSkeleton.mk A)).val) (fusionForm k C).IsIsotropic := by
  let := finiteUnits k C
  exact ClassifiedBy.ofEquiv supportOrderIso.toEquiv fun _ => rfl

end CondensableAlgebraClass
end CatLib
