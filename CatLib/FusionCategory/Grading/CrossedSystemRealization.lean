/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:30:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemCategory
public import CatLib.FusionCategory.Grading.NeutralMarking
public import CatLib.FusionCategory.Grading.Strong
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Fusion crossed products from Galindo's coherent systems -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory
open scoped Classical
set_option maxHeartbeats 1000000
universe u
variable {k G : Type u} [Field k] [Group G] {D : Type (u+1)} [Category.{u} D]
  [FusionCategory k D] (S : LinearData k G D)
set_option backward.isDefEq.respectTransparency false

/-- The unit is a product in any two mutually inverse degrees. -/
theorem split_unit (g : G) :
    ∃ X Y : S.Part, S.degree X = g⁻¹ ∧ S.degree Y = g ∧ Nonempty (X ⊗ Y ≅ 𝟙_ S.Part) := by
  let F := tensorRight ((S.data.R g⁻¹ g).obj (𝟙_ D))
  let : F.IsEquivalence := (S.translated_inv g⁻¹ g isTensorInvertible_unit).isEquivalence_tensorRight
  exact ⟨(S.tag g⁻¹).obj (F.objPreimage S.unitObj), (S.tag g).obj (𝟙_ D), rfl, rfl,
    ⟨S.tagIso (inv_mul_cancel g) (F.objObjPreimageIso S.unitObj)⟩⟩

def homogeneous : HomogeneousSystem k G S.Part where
  degree := S.degree
  mul _ _ := rfl
  orthogonal f h := OrthogonalSum.orthogonal f h
  models g := {
    A := D
    ss := IsMultifusionCategory.semisimple (k := k)
    equiv := (S.embedPiece g).asEquivalence
    additive := inferInstanceAs (S.embedPiece g).Additive
    map_linear := inferInstanceAs ((S.embedPiece g).Linear k) }
  unit := (bijective_algebraMap_end_map_iff k (S.piece 1).ι
    (Functor.FullyFaithful.ofFullyFaithful _) (𝟙_ S.Neutral)).mpr <|
    (bijective_algebraMap_end_map_iff k S.neutral (Functor.FullyFaithful.ofFullyFaithful _)
    (𝟙_ S.Neutral)).mp (bijective_algebraMap_end_of_iso S.contraction.symm
      (IsTensorCategory.unit_scalars (k := k) (C := D)))
  right X h := by
    let := rigidCategoryOfEquivalence (F := S.neutral) S.neutral.asEquivalence.toAdjunction
    let Y : S.Neutral := ⟨X,h⟩
    exact HasRightDual.mk (Yᘁ).obj (exact := mapExactPairing (S.piece 1).ι Y (Yᘁ))
  left X h := by
    let := rigidCategoryOfEquivalence (F := S.neutral) S.neutral.asEquivalence.toAdjunction
    let Y : S.Neutral := ⟨X,h⟩
    exact HasLeftDual.mk (ᘁY).obj (exact := mapExactPairing (S.piece 1).ι (ᘁY) Y)
  cover g := by
    obtain ⟨X,Y,h,e,⟨p⟩⟩ := S.split_unit g
    exact ⟨X,Y,h,e,⟨Retract.ofIso p.symm⟩⟩

variable [IsAlgClosed k] [Finite G]

/-- The additive envelope of the pairs is strongly graded. -/
theorem strong : S.homogeneous.grading.IsStrong := by
  rw [FusionGrading.strong_iff]
  intro g
  obtain ⟨X,Y,h,_,⟨p⟩⟩ := S.split_unit g⁻¹
  let J := S.homogeneous.inclusion
  refine ⟨J.obj X, ?_, FiniteTensorCategory.invertible_of_rightInverse k
    (Functor.Monoidal.μIso J X Y ≪≫ J.mapIso p ≪≫ (Functor.Monoidal.εIso J).symm)⟩
  rw [← h.trans (inv_inv g)]
  exact S.homogeneous.component X

abbrev marking : S.Neutral ≌ S.homogeneous.grading.Component 1 :=
  S.homogeneous.neutralEquivalence (S.piece 1).ι (Functor.FullyFaithful.ofFullyFaithful _)
    (fun X => X.property) (fun X h => ⟨⟨X,h⟩,⟨Iso.refl _⟩⟩)

/-- The original category and the degree-one summand of the crossed product. -/
def baseEquivalence : D ≌ S.homogeneous.grading.Component 1 :=
  S.neutral.asEquivalence.symm.trans S.marking

local instance neutralAdditive : S.neutral.asEquivalence.functor.Additive := inferInstanceAs S.neutral.Additive
local instance neutralLinear : S.neutral.asEquivalence.functor.Linear k := inferInstanceAs (S.neutral.Linear k)
local instance neutralMonoidal : S.neutral.asEquivalence.functor.Monoidal := inferInstanceAs S.neutral.Monoidal
local instance neutralInverse : S.neutral.asEquivalence.inverse.Monoidal := S.neutral.asEquivalence.inverseMonoidal

instance : S.baseEquivalence.functor.Additive :=
  inferInstanceAs (S.neutral.asEquivalence.inverse ⋙ S.marking.functor).Additive

instance : S.baseEquivalence.functor.Linear k :=
  inferInstanceAs ((S.neutral.asEquivalence.inverse ⋙ S.marking.functor).Linear k)

instance : S.baseEquivalence.functor.Monoidal :=
  inferInstanceAs (S.neutral.asEquivalence.inverse ⋙ S.marking.functor).Monoidal

end CatLib.CrossedSystem.LinearData
