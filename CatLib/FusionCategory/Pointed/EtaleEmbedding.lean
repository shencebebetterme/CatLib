/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:58:26 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.RightAdjoint
public import CatLib.FusionCategory.Pointed.InvertibleEtale

/-! # Algebra embeddings from the pointed part

The target can have arbitrary noninvertible summands. Its right-adjoint
image has nonvanishing products on invertible summands, so one can
construct algebra maps into the target without any assumption on the
separability of the image under the right adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding ClosedSimpleClasses CondensableAlgebraClass
open scoped Classical CategoryTheory.Obj
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]

section Map
variable [PointedFusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    {A : C} [MonObj A] {B : D} [MonObj B]

/-- A braided tensor functor from a pointed category carries a connected
étale algebra to an algebra mapping into any connected étale target
containing its invertible summands. Full faithfulness is unnecessary. -/
theorem IsConnectedEtaleAlgebraObject.hom_of_le_comap
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)
    (le : ha.invertibleSupport ≤ hb.invertibleSupport.comap (Units.map (Skeleton.monoidHom F))) :
    Nonempty (F.mapMon.obj (Mon.mk A) ⟶ Mon.mk B) := by
  let := SimpleClass.fintype k C
  obtain ⟨R,⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k F
  let := a.rightAdjointLaxMonoidal
  let := hb.1.1
  let := TensorFunctor.rightAdjoint_comm a B
  have d (x : (Skeleton C)ˣ) : Module.finrank k (rep x ⟶ R.obj B) =
      if x ∈ hb.invertibleSupport.comap (Units.map (Skeleton.monoidHom F)) then 1 else 0 := by
    let y := Units.map (Skeleton.monoidHom F) x
    let e : F.obj (rep x) ≅ rep y := (fromSkeletonToSkeletonIso _).symm
    let q := (FusionCenter.adjointHomLinearEquiv k a (rep x) B).trans
      (Linear.homCongr k e (Iso.refl B))
    exact q.finrank_eq.trans (hb.finrank_invertibleSupport y)
  obtain ⟨f⟩ := ha.hom_of_invertibleSupport_le
    (hb.nonzeroInvertibleProducts.rightAdjoint a) d le
  exact ⟨(a.mapMon.homEquiv (Mon.mk A) (Mon.mk B)).symm f⟩

/-- Under a pointed embedding the order on the image is detected
against arbitrary targets by the invertible support. -/
theorem CondensableAlgebraClass.mapEmbedding_le_iff_support_le (ff : F.FullyFaithful)
    (x : CondensableAlgebraClass k C) (y : CondensableAlgebraClass k D) :
    mapEmbedding F ff x ≤ y ↔ support (mapEmbedding F ff x) ≤ support y := by
  refine ⟨fun h => support_mono h, fun le => ?_⟩
  have h := Subgroup.comap_mono (f := Units.map (Skeleton.monoidHom F))
    (show (support (mapEmbedding F ff x)).val ≤ (support y).val from le)
  rw [support_mapEmbedding_comap] at h
  clear le
  revert h
  refine Quotient.inductionOn₂ x y ?_
  intro X Y h
  have a : IsConnectedEtaleAlgebraObject k X.obj.X := X.property
  have b : IsConnectedEtaleAlgebraObject k Y.obj.X := Y.property
  obtain ⟨f⟩ := a.hom_of_le_comap F b h
  exact (of_le_of_iff (a.map F ff) b).mpr ⟨f.hom, f.isMonHom_hom⟩

end Map

section Ambient
variable [FusionCategory k C] [BraidedCategory C] {A B : C} [MonObj A] [MonObj B]
    (a : IsConnectedEtaleAlgebraObject k A) (b : IsConnectedEtaleAlgebraObject k B)

/-- A pointed connected étale algebra embeds into a connected étale
algebra precisely when all its invertible summands occur there. -/
theorem IsConnectedEtaleAlgebraObject.le_iff_of_pointed (p : pointedSubcategory A) :
    of a ≤ of b ↔ a.invertibleSupport ≤ b.invertibleSupport := by
  let := SimpleClass.fintype k C
  let S := invertibles k C
  let := PointedFusionCategory.ofExisting k S.Category (invertibles_pointed k C)
  obtain ⟨x,eq⟩ := (pointed_range_iff a).mpr p
  change of a ≤ of b ↔ support (of a) ≤ support (of b)
  rw [← eq, mapEmbedding_le_iff_support_le]

/-- Intrinsic form in terms of algebra monomorphisms. -/
theorem IsConnectedEtaleAlgebraObject.embedding_iff_of_pointed (p : pointedSubcategory A) :
    (∃ f : A ⟶ B, IsMonHom f ∧ Mono f) ↔ a.invertibleSupport ≤ b.invertibleSupport :=
  (of_le_of_iff_embedding a b).symm.trans (a.le_iff_of_pointed b p)

end Ambient
end CatLib
