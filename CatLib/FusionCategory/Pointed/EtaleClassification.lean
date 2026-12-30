/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:34:00 +08:00
-/
module

public import CatLib.CategoryTheory.ThinSkeletonOrder
public import CatLib.Classification.InvariantEquivalence
public import CatLib.FusionCategory.Pointed.EtalePresentation
public import CatLib.GroupTheory.IsotropicOrder
public import CatLib.FusionCategory.Pointed.EtaleSupport
public import CatLib.FusionCategory.Pointed.Isometry
public import Mathlib.Algebra.Group.Shrink

/-! # Classification of connected étale algebras in pointed categories

Support identifies the embedding order on connected étale algebras with
inclusion of isotropic subgroups whose order is nonzero in the field. The scalar field, objects,
and morphisms can live in different universes. No nondegeneracy or pivotal structure is needed.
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
/-- The fibre of an arbitrary object computes the corresponding multiplicity. -/
theorem labelled_fibre {G : Type u} [CommGroup G] [Finite G] (v : cocycles G kˣ)
    (e : G ≃* (Skeleton C)ˣ) {A : C} :
    letI := GradedVec.twistedBraiding v.property
    ∀ (E : LinearBraidedEquivalence k C (Vec v)),
      (∀ g, Nonempty (E.equiv.functor.obj (rep (e g)) ≅ GradedVec.line k g)) →
      ∀ {X : Vec v}, (E.equiv.functor.obj A ≅ X) → ∀ g : G,
        Module.finrank k (X.obj.obj ⟨g⟩) =
          Module.finrank k (rep (e g) ⟶ A) := by
  let := GradedVec.twistedBraiding v.property
  intro E l X i g
  let f := LinearEquiv.ofBijective
    (E.equiv.functor.mapLinearMap k (X := rep (e g)) (Y := A))
    (E.equiv.fullyFaithfulFunctor.map_bijective _ _)
  let d := Linear.homCongr k (l g).some i
  exact ((f.trans d).trans (GradedVec.fromLineLinearEquiv X g)).finrank_eq.symm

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
  exact (labelled_fibre v e E l i g).trans (ha.finrank_invertibleSupport (e g))

end PointedBraiding

namespace IsConnectedEtaleAlgebraObject
variable {A B : C} [MonObj A] [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)

/-- Maps into an algebra with nonzero products are detected by inclusion
of supports. No separability of the target is needed. -/
theorem hom_of_invertibleSupport_le [IsCommMonObj B]
    (nz : NonzeroInvertibleProducts B) {K : Subgroup (Skeleton C)ˣ}
    (d : ∀ x : (Skeleton C)ˣ, Module.finrank k (rep x ⟶ B) = if x ∈ K then 1 else 0)
    (le : ha.invertibleSupport ≤ K) : Nonempty (Mon.mk A ⟶ Mon.mk B) := by
  let := finiteUnits k C
  obtain ⟨G,group,finite,v,e,E,l,_⟩ := exists_labelled_presentation k C
  let := GradedVec.twistedBraiding v.property
  let F := E.equiv.functor
  let := E.equiv.inverseMonoidal
  let : IsCommMonObj (F.mapMon.obj (Mon.mk B)).X := (F.mapCommMon.obj (CommMon.mk B)).comm
  have m : NonzeroInvertibleProducts (F.mapMon.obj (Mon.mk B)).X :=
    nz.rightAdjoint E.equiv.symm.toAdjunction
  have dx := etale_fibre v e ha E l (Iso.refl _)
  have dy (g : G) : Module.finrank k ((F.obj B).obj.obj ⟨g⟩) =
      if g ∈ K.comap e.toMonoidHom then 1 else 0 :=
    (labelled_fibre v e (A := B) E l (Iso.refl _) g).trans (d (e g))
  obtain ⟨f⟩ := GradedVec.SubgroupAlgebra.hom_of_support_le v
    (ha.map F E.equiv.fullyFaithfulFunctor) m dx dy (Subgroup.comap_mono le)
  exact ⟨E.equiv.mapMon.functor.preimage f⟩

/-- Support inclusion exactly detects algebra embeddings. -/
theorem le_iff_invertibleSupport_le :
    CondensableAlgebraClass.of ha ≤ CondensableAlgebraClass.of hb ↔
      ha.invertibleSupport ≤ hb.invertibleSupport := by
  refine ⟨ha.invertibleSupport_mono hb, fun le => ?_⟩
  let := hb.1.1
  obtain ⟨f⟩ := ha.hom_of_invertibleSupport_le hb.nonzeroInvertibleProducts
    hb.finrank_invertibleSupport le
  exact (CondensableAlgebraClass.of_le_of_iff ha hb).mpr ⟨f.hom,f.isMonHom_hom⟩

/-- Algebra isomorphism is detected by equality of the underlying supports. -/
theorem iso_iff_invertibleSupport_eq :
    Nonempty (Mon.mk A ≅ Mon.mk B) ↔ ha.invertibleSupport = hb.invertibleSupport := by
  rw [← CondensableAlgebraClass.of_eq_of_iff ha hb, le_antisymm_iff, le_antisymm_iff,
    ha.le_iff_invertibleSupport_le hb, hb.le_iff_invertibleSupport_le ha]

end IsConnectedEtaleAlgebraObject

/-- Over an arbitrary algebraically closed field, isotropy accounts
for commutativity and the order condition accounts for separability. -/
theorem PointedBraiding.exists_etale_iff_isotropic_card (k : Type u) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [PointedFusionCategory k C] [BraidedCategory C]
    (H : Subgroup (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (fusionForm k C).IsIsotropic H ∧ (Nat.card H : k) ≠ 0 ↔
      ∃ (A : C) (_ : MonObj A) (ha : IsConnectedEtaleAlgebraObject k A), ha.invertibleSupport = H := by
  let := finiteUnits k C
  obtain ⟨G,group,finite,v,e,E,l,d⟩ := exists_labelled_presentation k C
  let := GradedVec.twistedBraiding v.property
  let K := H.comap e.toMonoidHom
  have card : Nat.card K = Nat.card H :=
    Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun _ => Iff.rfl))
  have diag (h : (fusionForm k C).IsIsotropic H) (g : K) : v.val.2 g g = 1 :=
    (d g).symm.trans (h _ g.property)
  constructor
  · rintro ⟨h,order⟩
    obtain ⟨X,m,hx,dim⟩ := (GradedVec.SubgroupAlgebra.realize_etale_iff v (diag h)).mpr
      (by rwa [card])
    have ha := hx.map E.symm.equiv.functor E.symm.equiv.fullyFaithfulFunctor
    refine ⟨_,_,ha,?_⟩
    ext x
    obtain ⟨g,rfl⟩ := e.surjective x
    have p := (etale_fibre v e ha E l (E.equiv.counitIso.app X) g).symm.trans (dim g)
    simp only [K, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom] at p
    simpa using congrArg (fun n : ℕ => n = 1) p
  · rintro ⟨A,m,ha,eq⟩
    have hi : (fusionForm k C).IsIsotropic H := eq ▸ ha.invertibleSupport_isIsotropic
    refine ⟨hi,?_⟩
    rw [← card]
    apply (GradedVec.SubgroupAlgebra.realize_etale_iff v (diag hi)).mp
    refine ⟨_,_,ha.map E.equiv.functor E.equiv.fullyFaithfulFunctor,?_⟩
    simpa only [K,eq] using etale_fibre v e ha E l (Iso.refl _)

theorem PointedBraiding.exists_etale_iff (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [PointedFusionCategory k C] [BraidedCategory C]
    (H : Subgroup (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (fusionForm k C).IsIsotropic H ↔
      ∃ (A : C) (_ : MonObj A) (ha : IsConnectedEtaleAlgebraObject k A), ha.invertibleSupport = H := by
  let := finiteUnits k C
  rw [← exists_etale_iff_isotropic_card, and_iff_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem IsConnectedEtaleAlgebraObject.invertibleSupport_card_ne_zero
    {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    (Nat.card ha.invertibleSupport : k) ≠ 0 := by
  let := finiteUnits k C
  exact ((exists_etale_iff_isotropic_card k _).mpr ⟨A,_,ha,rfl⟩).2

end Pointed

namespace CondensableAlgebraClass

section Support
variable {k : Type u} [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

/-- The isotropic support increases along algebra embeddings. -/
def supportOrderHom :
    letI := finiteUnits k C
    CondensableAlgebraClass k C →o (fusionForm k C).IsotropicSubgroups := by
  let := finiteUnits k C
  refine ThinSkeleton.orderHom (fun A : (condensableAlgebras k C).FullSubcategory =>
    let h : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    (⟨h.invertibleSupport,h.invertibleSupport_isIsotropic⟩ :
      (fusionForm k C).IsotropicSubgroups)) ?_
  intro A B f
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
  exact ha.invertibleSupport_mono hb ⟨f⟩

/-- The support of an algebra class, with its proof of isotropy. -/
def support :
    letI := finiteUnits k C
    CondensableAlgebraClass k C → (fusionForm k C).IsotropicSubgroups :=
  letI := finiteUnits k C
  ⇑(supportOrderHom (k := k) (C := C))

@[simp] theorem support_of {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    letI := finiteUnits k C
    (support (of ha)).val = ha.invertibleSupport := rfl

theorem support_mono :
    letI := finiteUnits k C
    Monotone (support (k := k) (C := C)) := by
  let := finiteUnits k C
  exact (supportOrderHom (k := k) (C := C)).monotone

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

theorem support_injective :
    letI := finiteUnits k C
    Function.Injective (support (k := k) (C := C)) := by
  let := finiteUnits k C
  intro x y eq
  exact le_antisymm ((le_iff_support_le x y).mpr eq.le) ((le_iff_support_le y x).mpr eq.ge)

/-- The image of support in arbitrary characteristic. -/
theorem mem_range_support_iff (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups) :
    letI := finiteUnits k C
    H ∈ Set.range (support (k := k) (C := C)) ↔ (Nat.card H.val : k) ≠ 0 := by
  let := finiteUnits k C
  constructor
  · rintro ⟨x,rfl⟩
    refine Quotient.inductionOn x ?_
    intro A
    have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    exact ha.invertibleSupport_card_ne_zero
  intro order
  obtain ⟨A,m,ha,eq⟩ := (exists_etale_iff_isotropic_card k H.val).mp ⟨H.property,order⟩
  exact ⟨of ha,Subtype.ext eq⟩

/-- All isotropic subgroups occur precisely when the order of the
ambient group is invertible in the ground field. -/
theorem support_surjective_iff :
    letI := finiteUnits k C
    Function.Surjective (support (k := k) (C := C)) ↔ (Nat.card (Skeleton C)ˣ : k) ≠ 0 := by
  let := finiteUnits k C
  rw [(fusionForm k C).card_ne_zero_iff_isotropic]
  exact forall_congr' mem_range_support_iff

/-- When the order of the ambient group is invertible, the order
isomorphism requires no further characteristic hypothesis. -/
def supportOrderIsoOfCard (order : (Nat.card (Skeleton C)ˣ : k) ≠ 0) :
    letI := finiteUnits k C
    CondensableAlgebraClass k C ≃o (fusionForm k C).IsotropicSubgroups := by
  let := finiteUnits k C
  exact ⟨Equiv.ofBijective support ⟨support_injective, support_surjective_iff.mpr order⟩,
    fun {x y} => (le_iff_support_le x y).symm⟩

variable [CharZero k]

def supportOrderIso :
    letI := finiteUnits k C
    CondensableAlgebraClass k C ≃o (fusionForm k C).IsotropicSubgroups := by
  let := finiteUnits k C
  exact supportOrderIsoOfCard (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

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
