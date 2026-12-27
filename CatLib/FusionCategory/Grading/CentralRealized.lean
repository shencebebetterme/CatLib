/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:07:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralMarkingLift
public import CatLib.FusionCategory.Grading.CentralSquareDescent
public import CatLib.FusionCategory.Grading.CrossedReconstruction
public import CatLib.FusionCategory.Grading.SectorRealization
public import CatLib.FusionCategory.Grading.FixedExtension

/-! # Realizing a central marking by a braided crossed extension

Pass to the finite-sum completion and insert its opposite half-braidings.
The resulting crossed category retains the marking and its crossings on
every homogeneous object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {B K : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    [Category.{u} K] [MonoidalCategory K]
    [Preadditive K] [Linear k K] [MonoidalPreadditive K] [MonoidalLinear k K]

/-- Realize a centrally marked system using its given marking, without
first choosing a group action on the neutral category. -/
theorem HomogeneousSystem.exists_crossed (S : HomogeneousSystem k G K)
    (J : B ⥤ K) [J.Monoidal] [J.Full] [J.Faithful] [J.Additive] [J.Linear k]
    (b : ∀ W, HalfBraiding (J.obj W)) (h : IsCentralMarking J b)
    (image : ∀ m, (J ⋙ S.inclusion).essImage m ↔ S.grading.component k S.Total 1 m) :
    ∃ X : BraidedCrossedExtension k G B, ∃ r : S.Realization X.total.grading,
      PreservesHalfBraiding.Over r.functor J X.inclusion b X.markedHalf := by
  let F := h.centerLift ⋙ Center.forget K
  let : F.Full := inferInstanceAs J.Full
  let : F.Faithful := inferInstanceAs J.Faithful
  let : F.Additive := inferInstanceAs J.Additive
  let : F.Linear k := inferInstanceAs (J.Linear k)
  obtain ⟨W,hf,e,_,q⟩ := S.exists_marked h.centerLift image
  let I := S.inclusion ⋙ e.equiv.functor
  let X := W.crossing.marked hf (F ⋙ I) q.image q.braided
  let i : J ⋙ I ≅ X.inclusion := Iso.refl _
  refine ⟨X,S.restrict W.grading e,i,?_,?_⟩
  · apply isMonoidal_of_tensor
    intro A C
    have t : μ X.inclusion A C = μ (F ⋙ I) A C :=
      W.crossing.marked_tensorator hf (F ⋙ I) q.image q.braided A C
    change μ (J ⋙ I) A C ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ X.inclusion A C
    rw [Category.comp_id,tensorHom_id,id_whiskerRight,Category.id_comp,t,comp_μ,comp_μ F I]
    have f : μ F A C = μ J A C := by
      change 𝟙 _ ≫ μ J A C = _
      rw [Category.id_comp]
    rw [f]
    rfl
  · intro A M
    have p := (q.image ((F ⋙ I).obj A)).mp ⟨A,⟨Iso.refl _⟩⟩
    change μ I (J.obj A) M ≫ I.map ((b A).β M).hom ≫ δ I M (J.obj A) ≫
        I.obj M ◁ 𝟙 (I.obj (J.obj A)) =
      𝟙 (I.obj (J.obj A)) ▷ I.obj M ≫ (W.crossing.neutralIso p (I.obj M)).hom
    rw [whiskerLeft_id,id_whiskerRight,Category.comp_id,Category.id_comp]
    exact (q.neutral A M p).symm

namespace FusionGrading.FixedExtension

/-- Every centrally marked fixed extension is realized by a crossed category. -/
theorem exists_crossed (Y : FixedExtension k G B)
    (b : ∀ W, HalfBraiding (Y.2.neutralFunctor.obj W))
    (h : IsCentralMarking Y.2.neutralFunctor b) :
    ∃ X : BraidedCrossedExtension k G B, ∃ r : Y.2.system.Realization X.total.grading,
      PreservesHalfBraiding.Over r.functor Y.2.neutralFunctor X.inclusion b X.markedHalf :=
  Y.2.system.exists_crossed Y.2.neutralFunctor b h Y.markedData.data.baseInclusion_image

end FusionGrading.FixedExtension
end CatLib
