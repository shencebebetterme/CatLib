/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:48:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedModel
public import CatLib.CategoryTheory.Monoidal.Marking

/-!
# Brauer–Picard classification with a prescribed neutral category

A marking is a fully faithful linear tensor functor `B ⥤ C` with essential
image `C₁`. On the side of the bimodule data, one specifies a linear
tensor equivalence from `B` to the base of the data. Only homogeneous
objects and the two neutral embeddings occur in the comparison relation.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k] [Finite G]

namespace BrauerPicardData
variable (X : BrauerPicardData k G)

/-- The inclusion `B ⥤ C₁ ⥤ C` into the finite-sum completion. -/
abbrev baseInclusion := X.extension.neutralFunctor ⋙ X.system.inclusion

/-- The base inclusion has `essImage = C₁`. -/
theorem baseInclusion_image (Y : X.system.Total) :
    X.baseInclusion.essImage Y ↔ X.system.grading.component k X.system.Total 1 Y := by
  let p := X.system.grading.component k X.system.Total 1
  change (X.extension.marking.functor ⋙ p.ι).essImage Y ↔ p Y
  rw [Functor.essImage_comp_of_essSurj]
  constructor
  · rintro ⟨Z,⟨i⟩⟩
    exact p.prop_of_iso i Z.property
  · intro h
    exact ⟨⟨Y,h⟩,⟨Iso.refl _⟩⟩

/-- For a graded equivalence `e : C ≌ D`, the composite `B ⥤ C ⥤ D`
has essential image `D₁`. -/
theorem baseInclusion_comp_image (M : Model k G)
    (e : X.realize.grading.GradedEquivalence M.grading) (Y : M.category.carrier) :
    (X.baseInclusion ⋙ e.equiv.functor).essImage Y ↔
      M.grading.component k M.category.carrier 1 Y := by
  let p := M.grading.component k M.category.carrier 1
  constructor
  · rintro ⟨Z,⟨i⟩⟩
    exact p.prop_of_iso i (e.preserves 1 _ ((X.baseInclusion_image _).mp
      (X.baseInclusion.obj_mem_essImage Z)))
  · intro h
    have w := (e.component_iff 1 (e.equiv.inverse.obj Y)).mp
      (p.prop_of_iso (e.equiv.counitIso.app Y).symm h)
    obtain ⟨Z,⟨i⟩⟩ := (X.baseInclusion_image _).mpr w
    exact ⟨Z,⟨e.equiv.functor.mapIso i ≪≫ e.equiv.counitIso.app Y⟩⟩

end BrauerPicardData

variable (k G) (B : Type (u+1)) [Category.{u} B] [FusionCategory k B]

/-- Homogeneous extension data with a specified tensor equivalence
`B ≌ data.base.carrier`. The base may itself be a full subcategory. -/
structure MarkedBrauerPicardData where
  data : BrauerPicardData k G
  baseEquiv : B ≌ data.base.carrier
  [additive : baseEquiv.functor.Additive]
  [linear : baseEquiv.functor.Linear k]
  [monoidal : baseEquiv.functor.Monoidal]

attribute [instance] MarkedBrauerPicardData.additive MarkedBrauerPicardData.linear
  MarkedBrauerPicardData.monoidal

namespace MarkedBrauerPicardData
variable {k G B} (X Y : MarkedBrauerPicardData k G B)

/-- The embedding `B ⥤ C₁ ↪ Cₕₒₘ` before adjoining sums of different degrees. -/
abbrev neutral := X.baseEquiv.functor ⋙ X.data.extension.neutralFunctor

/-- Adjoin finite sums with marking `X.neutral ⋙ X.data.system.inclusion`. -/
def realize : MarkedModel k G B where
  model := X.data.realize
  marking := {
    functor := X.neutral ⋙ X.data.system.inclusion
    monoidal := inferInstanceAs (X.neutral ⋙ X.data.system.inclusion).Monoidal
    additive := inferInstanceAs (X.baseEquiv.functor ⋙ X.data.baseInclusion).Additive
    linear := inferInstanceAs ((X.baseEquiv.functor ⋙ X.data.baseInclusion).Linear k)
    full := inferInstanceAs (X.baseEquiv.functor ⋙ X.data.baseInclusion).Full
    faithful := inferInstanceAs (X.baseEquiv.functor ⋙ X.data.baseInclusion).Faithful
    image := fun Z => by
      change (X.baseEquiv.functor ⋙ X.data.baseInclusion).essImage Z ↔ _
      rw [Functor.essImage_comp_of_essSurj]
      exact X.data.baseInclusion_image Z }

/-- Two completions are equivalent over `B` exactly when the homogeneous
systems admit a comparison over `B`. The comparison includes the
monoidal isomorphism of the two inclusions. -/
theorem realize_eq_iff :
    X.realize.classOf = Y.realize.classOf ↔
      ∃ p : X.data.system.Comparison Y.data.system,
        MonoidallyIsomorphic (X.neutral ⋙ p.equiv.functor) Y.neutral := by
  unfold MonoidallyIsomorphic
  rw [MarkedModel.classOf_eq_iff, ← X.data.system.gradedEquivalence_over_iff Y.data.system
    X.neutral Y.neutral]
  refine exists_congr fun e => ?_
  let h := MonoidallyIsomorphic.assoc X.neutral X.data.system.inclusion e.equiv.functor
  change MonoidallyIsomorphic ((X.neutral ⋙ X.data.system.inclusion) ⋙ e.equiv.functor)
      Y.realize.marking.functor ↔
    MonoidallyIsomorphic (X.neutral ⋙ X.data.system.inclusion ⋙ e.equiv.functor)
      Y.realize.marking.functor
  exact ⟨fun w => h.symm.trans w, fun w => h.trans w⟩

/-- Extract the original products using the neutral subcategory of `M`.
The equivalence with `B` is obtained by factoring the input marking
through the reconstructed embedding of that subcategory. -/
theorem exists_extract (M : MarkedModel k G B) :
    ∃ X : MarkedBrauerPicardData k G B, X.data = M.model.extract ∧
      X.realize.classOf = M.classOf := by
  let A := M.model.extract
  let e := M.model.reconstruction
  obtain ⟨p,hp,lp,mp,i,hi⟩ := exists_marking_factor k M.marking.functor
    (A.baseInclusion ⋙ e.equiv.functor) fun Y =>
      (M.marking.image Y).trans (A.baseInclusion_comp_image M.model e Y).symm
  let X : MarkedBrauerPicardData k G B :=
    { data := A, baseEquiv := p, additive := hp, linear := lp, monoidal := mp }
  refine ⟨X,rfl,(MarkedModel.classOf_eq_iff _ _).mpr ⟨e,?_⟩⟩
  have w : MonoidallyIsomorphic (p.functor ⋙ A.baseInclusion ⋙ e.equiv.functor)
      M.marking.functor := ⟨i,hi⟩
  exact ((MonoidallyIsomorphic.assoc p.functor A.extension.neutralFunctor
    A.system.inclusion).whiskerRight e.equiv.functor).trans
      ((MonoidallyIsomorphic.assoc p.functor A.baseInclusion e.equiv.functor).trans w)

variable (k G B) in
/-- A homogeneous comparison `p` must carry the marking to the marking,
via a monoidal isomorphism `X.neutral ⋙ p.equiv.functor ≅ Y.neutral`. -/
def equivalence : Setoid (MarkedBrauerPicardData k G B) where
  r X Y := ∃ p : X.data.system.Comparison Y.data.system,
    MonoidallyIsomorphic (X.neutral ⋙ p.equiv.functor) Y.neutral
  iseqv := {
    refl X := (X.realize_eq_iff X).mp rfl
    symm := fun {X Y} h => (Y.realize_eq_iff X).mp ((X.realize_eq_iff Y).mpr h).symm
    trans := fun {X Y Z} h g => (X.realize_eq_iff Z).mp
      (((X.realize_eq_iff Y).mpr h).trans ((Y.realize_eq_iff Z).mpr g)) }

variable (k G B) in
/-- Marked Brauer–Picard data modulo homogeneous comparison over `B`. -/
abbrev Classes := Quotient (equivalence k G B)

/-- Realization gives the bijection `[X] ↦ [X.realize]` of marked classes. -/
def realizeEquiv (k G : Type u) [Field k] [Group G] [IsAlgClosed k] [Finite G]
    (B : Type (u+1)) [Category.{u} B] [FusionCategory k B] :
    Classes k G B ≃ MarkedModel.Classes k G B := by
  let f : Classes k G B → MarkedModel.Classes k G B :=
    Quotient.lift (fun X => X.realize.classOf) (fun X Y => (X.realize_eq_iff Y).mpr)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun X Y h => Quotient.sound ((X.realize_eq_iff Y).mp h)
  · intro y
    refine Quotient.inductionOn y fun M => ?_
    obtain ⟨X,_,h⟩ := exists_extract M
    exact ⟨Quotient.mk _ X,h⟩

end MarkedBrauerPicardData

/-- Classification of faithful `G`-extensions of `B` up to graded linear
tensor equivalence respecting the fixed neutral embedding. -/
def markedBrauerPicardClassification :
    MarkedModel.Classes k G B ≃ MarkedBrauerPicardData.Classes k G B :=
  (MarkedBrauerPicardData.realizeEquiv k G B).symm

@[simp] theorem markedBrauerPicardClassification_symm_mk (X : MarkedBrauerPicardData k G B) :
    (markedBrauerPicardClassification k G B).symm (Quotient.mk _ X) = X.realize.classOf := rfl

/-- The forward map uses the original homogeneous pieces, universal products
and associator of `M`. Only the identification with `B` has to be chosen. -/
theorem markedBrauerPicardClassification_mk (M : MarkedModel k G B) :
    ∃ X : MarkedBrauerPicardData k G B, X.data = M.model.extract ∧
      markedBrauerPicardClassification k G B M.classOf = Quotient.mk _ X := by
  obtain ⟨X,hX,e⟩ := MarkedBrauerPicardData.exists_extract M
  refine ⟨X,hX,?_⟩
  apply (markedBrauerPicardClassification k G B).symm.injective
  rw [Equiv.symm_apply_apply, markedBrauerPicardClassification_symm_mk]
  exact e.symm

end CatLib.FusionGrading
