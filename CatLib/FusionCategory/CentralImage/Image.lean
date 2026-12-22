/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:55:31 +08:00
-/
module

public import CatLib.FusionCategory.CentralImage.Equivalence
public import CatLib.FusionCategory.Witt.Uniqueness
public import CatLib.FusionCategory.Grading.NeutralDescentFusion

/-! # Identifying the image of a central functor by uniqueness of its algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
universe v u w
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} {B : Type w} [Category.{v} C] [Category.{v} B]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k B]
    (F : C ⥤ B) [F.Monoidal] [F.Additive] [F.Linear k] (A : Mon C) [IsCommMonObj A.X]

/-- If the dimension precludes full faithfulness, the unique nontrivial connected
étale algebra recovers the tensor image. -/
theorem UnitCrossing.image (p : UnitCrossing F)
    (d : fusionGlobalFPDim (C:=B) k < fusionGlobalFPDim (C:=C) k)
    (uniq : ∀ T : Mon C, IsConnectedEtaleAlgebraObject k T.X →
      Nonempty (Mon.trivial C ≅ T) ∨ Nonempty (T ≅ A)) :
    letI := (subquotientImage.isTensorSubcategory k F).fusionOfAmbient k
    letI := RightModules.negativeMonoidal A.X
    ∃ E : (subquotientImage F).FullSubcategory ≌ RightModules A.X,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let P := subquotientImage F
  let := subquotientImage.isMonoidal k F
  let := (subquotientImage.isTensorSubcategory k F).fusionOfAmbient k
  let := ((subquotientImage.isTensorSubcategory k F).fusionOfAmbient k).rigid
  let G := subquotientImage.corestrict F
  let _ := SimpleClass.fintype k C
  let _ := SimpleClass.fintype k P.FullSubcategory
  let : G.Linear k := ⟨fun f r => (subquotientImage F).ι.map_injective (F.map_smul r f)⟩
  obtain ⟨I,⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k G
  have q : UnitCrossing G := p.corestrict
  rcases uniq _ (q.etale k a) with e | e
  · have ff := fullyFaithfulOfUnitIso k a ((Mon.forget C).mapIso e.some)
    exact (d.not_ge (FusionImage.globalFPDim_le (k:=k) F
      (ff.comp P.fullyFaithfulι))).elim
  · exact q.equivalence k a (subquotientImage.dominant_corestrict F) e.some

theorem UnitCrossing.embedding (p : UnitCrossing F)
    (d : fusionGlobalFPDim (C:=B) k < fusionGlobalFPDim (C:=C) k)
    (uniq : ∀ T : Mon C, IsConnectedEtaleAlgebraObject k T.X →
      Nonempty (Mon.trivial C ≅ T) ∨ Nonempty (T ≅ A)) :
    letI := RightModules.negativeMonoidal A.X
    ∃ G : RightModules A.X ⥤ B, G.Additive ∧ G.Linear k ∧ Nonempty G.Monoidal ∧ Nonempty G.FullyFaithful := by
  let := subquotientImage.isMonoidal k F
  let := (subquotientImage.isTensorSubcategory k F).fusionOfAmbient k
  let := RightModules.negativeMonoidal A.X
  obtain ⟨E,l,⟨m⟩⟩ := p.image k F A d uniq
  let := E.inverseMonoidal
  let := E.inverse.additive_of_preserves_binary_products
  exact ⟨E.inverse ⋙ (subquotientImage F).ι,inferInstance,inferInstance,⟨inferInstance⟩,
    ⟨E.fullyFaithfulInverse.comp (subquotientImage F).fullyFaithfulι⟩⟩

end CatLib.TensorFunctor
