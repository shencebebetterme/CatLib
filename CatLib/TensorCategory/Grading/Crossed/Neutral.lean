/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:39:20 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Realization
public import CatLib.TensorCategory.Grading.Clifford.TranslatePair
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # The neutral component of an abelian crossed product -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory Category MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G] {D : Type (u+1)} [Category.{u} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (S : LinearData k G D)

def mark : S.Neutral ⥤ (S.grading.grade 1).FullSubcategory :=
  (S.grading.grade 1).lift ((S.piece 1).ι ⋙ S.singleton) fun X => by
    change S.grading.grade 1 (S.singleton.obj X.obj)
    exact (congrArg (fun g => S.grading.grade g (S.singleton.obj X.obj))
      (show S.degree X.obj = 1 from X.property)).mp (S.graded X.obj)

instance : S.mark.IsEquivalence where
  full := by unfold mark; infer_instance
  faithful := by unfold mark; infer_instance
  essSurj := ⟨fun X => by
    obtain ⟨V,⟨e⟩⟩ := S.represent X.property
    exact ⟨(S.embedPiece 1).obj V,⟨(S.grading.grade 1).isoMk e⟩⟩⟩

instance : S.mark.Additive := by unfold mark; infer_instance
instance : S.mark.Linear k :=
  ⟨fun f c => ObjectProperty.hom_ext _ (((S.piece 1).ι ⋙ S.singleton).map_smul c f)⟩
instance : S.mark.Monoidal := monoidalLift (S.grading.grade 1)
    ((S.piece 1).ι ⋙ S.singleton) (fun X => (S.mark.obj X).property)

def base : D ⥤ (S.grading.grade 1).FullSubcategory := S.neutral.asEquivalence.inverse ⋙ S.mark

local instance : S.neutral.asEquivalence.functor.Additive := inferInstanceAs S.neutral.Additive
local instance : S.neutral.asEquivalence.functor.Linear k := inferInstanceAs (S.neutral.Linear k)
local instance : S.neutral.asEquivalence.functor.Monoidal := inferInstanceAs S.neutral.Monoidal
local instance : S.neutral.asEquivalence.inverse.Monoidal := S.neutral.asEquivalence.inverseMonoidal

instance : S.base.IsEquivalence := by unfold base; infer_instance
instance : S.base.Additive := by unfold base; infer_instance
instance : S.base.Linear k := by unfold base; infer_instance
instance : S.base.Monoidal := by unfold base; infer_instance

theorem scalars (p : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    Function.Bijective (algebraMap k (End (𝟙_ (Mat_ S.Part)))) := by
  let J := S.base ⋙ (S.grading.grade 1).ι
  exact bijective_algebraMap_end_of_iso (Functor.Monoidal.εIso J).symm
    ((bijective_algebraMap_end_map_iff k J (Functor.FullyFaithful.ofFullyFaithful _) _).mpr p)

end CatLib.CrossedSystem.LinearData
