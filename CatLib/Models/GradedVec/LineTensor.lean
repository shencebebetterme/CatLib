/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Monoidal
public import CatLib.Models.GradedVec.Line
import Mathlib.CategoryTheory.Conj

/-! # Convolution of homogeneous lines

Only the pair of supporting degrees contributes to the convolution of two homogeneous lines.
This identifies their tensor product with the line in the product degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.GradedObject.Monoidal

namespace CatLib

/-- If every endomorphism of `X` is a unique scalar, the same holds for an
isomorphic object `Y`. Conjugation by `e` preserves scalar multiples of the identity. -/
theorem bijective_algebraMap_end_of_iso {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {X Y : C} (e : X ≅ Y) (h : Function.Bijective (algebraMap k (End X))) :
    Function.Bijective (algebraMap k (End Y)) := by
  have natural : ⇑(algebraMap k (End Y)) = e.conj ∘ algebraMap k (End X) := by
    funext a
    apply End.ext
    change a • 𝟙 _ = e.inv ≫ (a • 𝟙 _) ≫ e.hom
    simp
  rw [natural]
  exact e.conj.bijective.comp h

namespace GradedVec

universe u
variable {k G : Type u} [Field k] [Monoid G]

section Concentrated

variable (X Y : GradedObject (Additive G) (ModuleCat.{u} k)) (g h : Additive G)
variable (hX : ∀ i, i ≠ g → IsZero (X i)) (hY : ∀ j, j ≠ h → IsZero (Y j))

include hX hY

/-- In the product degree the coproduct inclusion of the only potentially nonzero
summand is an isomorphism. Its inverse is the projection onto that summand. -/
def tensorComponentIso : X g ⊗ Y h ≅ tensorObj X Y (g + h) := by
  classical
  let project (a b : Additive G) (_ : a + b = g + h) : X a ⊗ Y b ⟶ X g ⊗ Y h :=
    if ha : a = g then
      if hb : b = h then eqToHom (by rw [ha, hb]) else 0
    else 0
  refine ⟨ιTensorObj X Y g h _ rfl, tensorObjDesc project, ?_, ?_⟩
  · simp [project]
  · apply tensorObj_ext
    intro a b hab
    by_cases ha : a = g
    · subst a
      by_cases hb : b = h
      · subst b
        simp [project]
      · exact ((tensorLeft (X g)).map_isZero (hY b hb)).eq_of_src _ _
    · exact ((tensorRight (Y b)).map_isZero (hX a ha)).eq_of_src _ _

/-- In every other degree all summands in the convolution are zero. -/
theorem isZero_tensorComponent {t : Additive G} (ht : t ≠ g + h) : IsZero (tensorObj X Y t) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply tensorObj_ext
  intro a b hab
  by_cases ha : a = g
  · subst a
    have hb : b ≠ h := fun e ↦ ht (by rw [← hab, e])
    exact ((tensorLeft (X g)).map_isZero (hY b hb)).eq_of_src _ _
  · exact ((tensorRight (Y b)).map_isZero (hX a ha)).eq_of_src _ _

end Concentrated

variable (k)

omit [Monoid G] in
/-- The graded family underlying the line has a zero object in each other degree. -/
theorem isZero_lineFamily {g : G} (i : Additive G) (hi : i ≠ Additive.ofMul g) :
    IsZero (family k G (line k g).obj i) :=
  ModuleCat.isZero_iff_subsingleton.mpr (line_off k hi.symm)

/-- The convolution of the lines in degrees `g` and `h` has the same fibre as the
line in degree `g * h` at every `i`. -/
def lineTensorComponent (g h i : G) :
    tensorObj (family k G (line k g).obj) (family k G (line k h).obj) (Additive.ofMul i) ≅
      (eval k i).obj (line k (g * h)) := by
  classical
  let X := family k G (line k g).obj
  let Y := family k G (line k h).obj
  by_cases hi : i = g * h
  · subst i
    exact (tensorComponentIso X Y (Additive.ofMul g) (Additive.ofMul h)
        (isZero_lineFamily k) (isZero_lineFamily k)).symm ≪≫
      (lineSelf k g ⊗ᵢ lineSelf k h) ≪≫ (λ_ (ModuleCat.of k k)) ≪≫ (lineSelf k (g * h)).symm
  · exact (isZero_tensorComponent X Y (Additive.ofMul g) (Additive.ofMul h)
      (isZero_lineFamily k) (isZero_lineFamily k) hi).iso
      (ModuleCat.isZero_iff_subsingleton.mpr (line_off k (Ne.symm hi)))

open Classical in
/-- The line of degree one has the homogeneous components of the convolution unit. -/
def lineUnitComponent (i : G) : (eval k i).obj (line k (1 : G)) ≅
    (tensorUnit : GradedObject (Additive G) (ModuleCat.{u} k)) (Additive.ofMul i) := by
  classical
  by_cases hi : i = 1
  · subst i
    exact lineSelf k 1 ≪≫ tensorUnit₀.symm
  · exact (ModuleCat.isZero_iff_subsingleton.mpr (line_off k (Ne.symm hi))).iso
      (isInitialTensorUnitApply (Additive.ofMul i) hi).isZero

/-- Under convolution, tensoring two homogeneous lines multiplies their degrees in order. -/
def lineTensorIso (g h : G) : line k g ⊗ line k h ≅ line k (g * h) :=
  ObjectProperty.isoMk _ (Discrete.natIso fun i ↦ lineTensorComponent k g h i.as)

/-- The unit of convolution is the line supported in the identity degree. -/
def lineUnitIso (G : Type u) [Monoid G] : line k (1 : G) ≅ 𝟙_ (GradedVec k G) :=
  ObjectProperty.isoMk _ (Discrete.natIso fun i ↦ lineUnitComponent k i.as)

/-- The canonical scalar map identifies the endomorphism ring of the convolution unit
with the field. Conjugation by the unit isomorphism carries multiplication by a scalar
on the line to multiplication by the same scalar on the unit. -/
theorem unit_scalars (G : Type u) [Monoid G] :
    Function.Bijective (algebraMap k (End (𝟙_ (GradedVec k G)))) := by
  exact bijective_algebraMap_end_of_iso (lineUnitIso k G) (line_scalars k 1)

end GradedVec

end CatLib
