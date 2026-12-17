/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:16:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReassociationComparison
public import CatLib.FusionCategory.Grading.NeutralMarking
public import CatLib.FusionCategory.Grading.ScalarEquivalence

/-! # The fourth obstruction and categorical realizability

Fix homogeneous multiplication, its neutral marking and the individual
reassociation maps. A realization takes values in a faithfully graded
fusion category, identifies every homogeneous piece and carries the scaled
reassociations to the associator of that category. There is no source
pentagon among its fields. With a module presentation of the five edges,
such a realization exists exactly when `O₄ = 0`.

See ENO, *Fusion categories and homotopy theory*, §§8.5–8.6.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.GradedStructure
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {H : Type (u+1)}
  [Category.{u} H] [Preadditive H] [Linear k H] {A : TensorReassociation H}
  (D : A.GradedStructure k G)

/-- A fusion realization of the graded multiplication with tensorator `μ`
and correction `a`. Every object in degree `g` must be obtained from that piece. -/
structure FusionRealization (a : G → G → G → kˣ) where
  C : Type (u+1)
  [cat : Category.{u} C]
  [fusion : FusionCategory k C]
  [finite : Fintype (SimpleClass C)]
  grading : FusionGrading k C G
  faithful : grading.IsFaithful
  F : H ⥤ C
  [additive : F.Additive]
  [linear : F.Linear k]
  ff : F.FullyFaithful
  preserves (X : H) : grading.component k C (D.grade X) (F.obj X)
  exhaustive (g : G) {Y : C} : grading.component k C g Y →
    ∃ X, D.grade X = g ∧ Nonempty (F.obj X ≅ Y)
  μ (X Y : H) : F.obj X ⊗ F.obj Y ≅ F.obj (A.tensor X Y)
  natural {X Y X' Y' : H} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ F.map (A.map f g)
  associativity (X Y Z : H) :
    (μ X Y).hom ▷ F.obj Z ≫ (μ (A.tensor X Y) Z).hom ≫ F.map ((D.rescale a).α X Y Z) =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (μ Y Z).hom ≫
        (μ X (A.tensor Y Z)).hom

attribute [instance] FusionRealization.cat FusionRealization.fusion FusionRealization.finite
  FusionRealization.additive FusionRealization.linear

variable {D}

/-- Faithfulness reflects the ambient pentagon back to the scaled reassociation. -/
theorem FusionRealization.pentagon {a : G → G → G → kˣ} (r : D.FusionRealization a) :
    ∀ Z, (D.rescale a).PentagonAt Z := by
  let := r.ff.faithful
  exact (D.rescale a).pentagon_of_faithful r.F r.μ r.natural r.associativity

variable [Finite G] {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
  (S : D.ExtensionData B) (j : D.Correction)

/-- Given a correction, construct a realization by finite matrices over the
pieces. Its tensor product on singletons is the specified multiplication. -/
def ExtensionData.realization : D.FusionRealization j.val where
  C := (S.system j).Total
  grading := (S.system j).grading
  faithful := (S.system j).faithful
  F := (S.system j).inclusion
  additive := inferInstanceAs (S.system j).inclusion.Additive
  linear := inferInstanceAs ((S.system j).inclusion.Linear k)
  ff := Functor.FullyFaithful.ofFullyFaithful (S.system j).inclusion
  preserves := (S.system j).component
  exhaustive := (S.system j).exists_singleton
  μ := Functor.Monoidal.μIso (S.system j).inclusion
  natural := Functor.LaxMonoidal.μ_natural (S.system j).inclusion
  associativity := Functor.LaxMonoidal.associativity (S.system j).inclusion

/-- The resulting neutral category is tensor equivalent to the prescribed `B`. -/
def ExtensionData.marking : B ≌ (S.system j).grading.Component 1 :=
  (S.system j).neutralEquivalence (S.neutralFunctor j) S.ff S.neutral S.exhaustive

instance : (S.marking j).functor.Monoidal := by unfold ExtensionData.marking; infer_instance
instance : (S.marking j).functor.Additive := by unfold ExtensionData.marking; infer_instance
instance : (S.marking j).functor.Linear k := by unfold ExtensionData.marking; infer_instance

include S in
/-- A given cochain gives an actual fusion realization iff it solves the pentagon. -/
theorem ExtensionData.realizable_iff (a : G → G → G → kˣ) :
    Nonempty (D.FusionRealization a) ↔ ∀ Z, (D.rescale a).PentagonAt Z :=
  ⟨fun ⟨r⟩ => r.pentagon,fun h => ⟨S.realization ⟨a,h⟩⟩⟩

variable {M : Type*} [Category* M] [MonoidalCategory M] [MonoidalLeftAction M H]
  (P : D.ModulePresentation M)

include S in
/-- The fourth obstruction vanishes precisely when the given multiplication
has a realization in a faithfully graded fusion category after scalar adjustment. -/
theorem ModulePresentation.obstruction₄_eq_zero_iff_realizable :
    P.obstruction₄ = 0 ↔ ∃ a, Nonempty (D.FusionRealization a) := by
  rw [P.obstruction₄_eq_zero_iff]
  exact ⟨fun ⟨j⟩ => ⟨j.val,⟨S.realization j⟩⟩, fun ⟨a,⟨r⟩⟩ => ⟨⟨a,r.pentagon⟩⟩⟩

/-- A choice of corrected multiplication from cohomological vanishing. -/
def ModulePresentation.correctionOfVanishing (h : P.obstruction₄ = 0) : D.Correction :=
  (P.obstruction₄_eq_zero_iff.mp h).some

/-- The actual graded extension obtained from vanishing, with its neutral marking. -/
abbrev ModulePresentation.extension (h : P.obstruction₄ = 0) :=
  S.system (P.correctionOfVanishing h)

end CatLib.TensorReassociation.GradedStructure
