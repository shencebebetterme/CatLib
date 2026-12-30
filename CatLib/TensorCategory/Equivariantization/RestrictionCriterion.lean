/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:25:51 +08:00
-/
module

public import CatLib.FusionCategory.DominantAugmentation
public import CatLib.TensorCategory.Equivariantization.EtaleDescent

/-! # A criterion for restriction of equivariance

Start with a presentation of the source by an equivariantization. If
the induced unit of a dominant braided functor has trivial underlying
object in this presentation, the functor is restriction to a subgroup.
The comparison keeps track of the algebra, its index and the monoidal
structure on the functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory EquivariantObject TensorFunctor
open scoped EquivariantObject.SubgroupAction FiniteGroupRepresentations Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]
    [CategoricalGroupAction G B] [TensorGroupAction k G B] [IsBraidedGroupAction G B]
    (E : LinearBraidedEquivalence k C (EquivariantObject G B))

/-- A connected étale algebra with trivial carrier gives an augmentation
after restriction. The two dimension formulas use the same subgroup. -/
theorem LinearBraidedEquivalence.coset_augmentation {A : C} [MonObj A]
    (a : IsConnectedEtaleAlgebraObject k A) (t : IsSumOfTensorUnits (E.equiv.functor.obj A).obj) :
    ∃ (H : Subgroup G)
      (_ : (E.equiv.functor ⋙ restrict H B).mapMon.obj (Mon.mk A) ⟶
        Mon.trivial (EquivariantObject H B)),
      Nonempty (E.equiv.functor.mapMon.obj (Mon.mk A) ≅ cosetAlgebra k H B) ∧
      fusionFPDim k A = H.index ∧
      fusionGlobalFPDim (C := C) k / fusionFPDim k A =
        fusionGlobalFPDim (C := EquivariantObject H B) k := by
  let M := E.equiv.functor
  let := M.monObjObj A
  obtain ⟨H,⟨i⟩⟩ := exists_cosetAlgebra_of_isSum (a.map M E.equiv.fullyFaithfulFunctor) t
  let χ := (Functor.mapMonCompIso (F := M) (G := restrict H B)).hom.app (Mon.mk A) ≫
    (restrict H B).mapMon.map i.hom ≫ cosetCharacter k H B
  have fp : fusionFPDim k A = fusionFPDim k (cosetAlgebra k H B).X :=
    (fusionFPDim_map k M (fun X Y => (Functor.Monoidal.μIso M X Y).symm)
      (Functor.Monoidal.εIso M).symm A).symm.trans (fusionFPDim_iso k ((Mon.forget _).mapIso i))
  refine ⟨H,χ,⟨i⟩,fp.trans (fpDim_cosetAlgebra k H B),?_⟩
  rw [fp,fusionGlobalFPDim_equivalence k E.equiv,coset_dimension]

variable [CharZero k] {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k] {R : D ⥤ C} [R.LaxMonoidal]

/-- A sufficient criterion using a given presentation of the source.
The triviality hypothesis involves only the carrier of R(𝟙). -/
theorem IsDominant.restriction_of_isSum (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (t : IsSumOfTensorUnits (E.equiv.functor.obj (R.obj (𝟙_ D))).obj) :
    ∃ (H : Subgroup G) (J : LinearBraidedEquivalence k D (EquivariantObject H B))
      (i : F ⋙ J.equiv.functor ≅ E.equiv.functor ⋙ restrict H B),
      i.hom.IsMonoidal ∧
      Nonempty (E.equiv.functor.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ≅ cosetAlgebra k H B) ∧
      fusionFPDim k (R.obj (𝟙_ D)) = H.index := by
  let := (adjunction_additive a).1
  obtain ⟨H,χ,m,d,g⟩ := E.coset_augmentation (induced_condensable (k := k) a) t
  have q : IsDominant (E.equiv.functor ⋙ restrict H B) :=
    (dominant_restrict H B).of_comp_iso (Iso.inverseCompIso (G := E.equiv)
      (H := restrict H B) (Iso.refl _))
  obtain ⟨J,i,mi⟩ := dom.equivalence_of_augmentation a (E.equiv.functor ⋙ restrict H B)
    q χ ((dom.fusionGlobalFPDim_div_induced k a).symm.trans g)
  exact ⟨H,J,i,mi,m,d⟩

end CatLib
