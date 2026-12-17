/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:29:48 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import CatLib.CategoryTheory.Semisimple.TensorComparison
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.FusionCategory.Pointed.Basic
public import CatLib.Models.GradedVec.LineTensor
public import Mathlib.Algebra.Group.Shrink

/-! # Graded multiplicity spaces for group-labelled simple objects

For simple representatives S_g, the functor X ↦ (Hom(S_g,X))_g is a linear equivalence.
The isomorphisms S_g ⊗ S_h ≅ S_{gh} extend to a natural tensor comparison on all
graded multiplicity spaces. Each object is a finite sum, although the set of labels
can be infinite. Identifying the associativity defect is the next step in the
classification by third cohomology.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedFusionCategory
open CategoryTheory CategoryTheory.MonoidalCategory
universe u v
variable (k : Type u) [Field k] {C : Type v} [Category.{u} C]

/-- A labelling with the multiplication rules of a group gives a graded linear
equivalence. Its unit and tensor comparisons need not yet be coherent. -/
theorem gradedPresentationWithLabels [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type u} [Group G]
    (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X) (label : G ≃ SimpleClass C)
    (unit : Nonempty ((label 1).rep ≅ 𝟙_ C))
    (pair : ∀ g h : G, Nonempty ((label (g * h)).rep ≅ (label g).rep ⊗ (label h).rep)) :
    ∃ e : C ≌ GradedVec k G, e.functor.Linear k ∧
      Nonempty (𝟙_ (GradedVec k G) ≅ e.functor.obj (𝟙_ C)) ∧
      Nonempty (curriedTensorPre e.functor ≅ curriedTensorPost e.functor) ∧
      ∀ g : G, Nonempty (e.functor.obj (label g).rep ≅ GradedVec.line k g) := by
  let := LocallyFinite.of_split_semisimple k split ss
  let F := SimpleClass.multiplicities (k := k) label
  let lineIso := SimpleClass.multiplicitiesRepIso label split
  refine ⟨SimpleClass.gradedEquivalence label split ss, inferInstanceAs (F.Linear k),
    ⟨(GradedVec.lineUnitIso k G).symm ≪≫ (lineIso 1).symm ≪≫ F.mapIso unit.some⟩,
    ?_, fun g => ⟨lineIso g⟩⟩
  refine ⟨Semisimple.tensorComparison k F split ss (fun i j => ?_)⟩
  let a := label.symm i
  let b := label.symm j
  rw [← label.apply_symm_apply i, ← label.apply_symm_apply j]
  exact (lineIso a ⊗ᵢ lineIso b) ≪≫ GradedVec.lineTensorIso k a b ≪≫
    (lineIso (a * b)).symm ≪≫ F.mapIso (pair a b).some

variable [PointedFusionCategory k C]

/-- For a split pointed fusion category and a realization G of its invertible classes,
graded multiplicities preserve tensor products up to a natural isomorphism. -/
theorem gradedPresentationOn (split : IsSplit k C) {G : Type u} [Group G]
    (uG : G ≃* (Skeleton C)ˣ) :
    ∃ e : C ≌ GradedVec k G, e.functor.Linear k ∧ Nonempty (𝟙_ (GradedVec k G) ≅ e.functor.obj (𝟙_ C)) ∧
      Nonempty (curriedTensorPre e.functor ≅ curriedTensorPost e.functor) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let s := simpleClassEquivTensorUnits ((inferInstance : PointedTensorCategory k C).pointed)
  let label := uG.toEquiv.trans s.symm
  have degree (a : G) : toSkeleton (label a).rep = (uG a : Skeleton C) := by
    exact (simpleClassEquivTensorUnits_val _ _).symm.trans (congrArg Units.val (s.apply_symm_apply _))
  let unit := toSkeleton_eq_toSkeleton_iff.mp ((degree 1).trans (by rw [map_one]; rfl) :
    toSkeleton (label 1).rep = toSkeleton (𝟙_ C))
  have pair (g h : G) : Nonempty ((label (g*h)).rep ≅ (label g).rep ⊗ (label h).rep) := by
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [Skeleton.toSkeleton_tensorObj, degree, degree, degree, map_mul]
    rfl
  let ss := IsMultifusionCategory.semisimple (C := C) (k := k)
  obtain ⟨e, lin, u, m, _⟩ := gradedPresentationWithLabels k split ss label unit pair
  exact ⟨e, lin, u, m⟩

/-- Over an algebraically closed field, every pointed fusion category admits a finite
grading group G and a linear equivalence to graded spaces with natural tensor and unit comparisons. -/
theorem exists_gradedPresentation [IsAlgClosed k] :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (e : C ≌ GradedVec k G),
      e.functor.Linear k ∧ Nonempty (𝟙_ (GradedVec k G) ≅ e.functor.obj (𝟙_ C)) ∧
      Nonempty (curriedTensorPre e.functor ≅ curriedTensorPost e.functor) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let : Finite (Skeleton C)ˣ := Finite.of_equiv _ (simpleClassEquivTensorUnits ((inferInstance : PointedTensorCategory k C).pointed))
  let G := Shrink.{u} (Skeleton C)ˣ
  let uG : G ≃* (Skeleton C)ˣ := { (equivShrink _).symm with map_mul' := equivShrink_symm_mul }
  let : Finite G := Finite.of_equiv _ uG.symm.toEquiv
  exact ⟨G, inferInstance, inferInstance, gradedPresentationOn k (split_of_isAlgClosed C k) uG⟩

end CatLib.PointedFusionCategory
