/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:18:18 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Recognition

/-! # Recognition from two-element fibers on simple objects

A negative involution interchanges the two lifts over a simple object.
Its dimension distinguishes the lifts, so no distinct simple classes are
identified after lifting to the sphericalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open Functor.Monoidal
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

universe u v
variable {T E : Type (max u v)} [Category.{v} T] [Category.{v} E]
    [FusionCategory ℂ T] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
    (F : T ⥤ E) [F.Monoidal] [F.Additive] [F.Linear ℂ] (p : PivotalStructure T)
    (hs : p.IsSpherical) (simpF : ∀ X : T, Simple X → Simple (F.obj X))

local notation "L" => recognize F p hs simpF

def recognizeLabel (i : SimpleClass T) : SimpleClass (Cover E) :=
  let := recognize_simple F p hs simpF i.rep
  SimpleClass.of ((L).obj i.rep)

def recognizeRep (i : SimpleClass T) :
    (recognizeLabel F p hs simpF i).rep ≅ (L).obj i.rep :=
  let := recognize_simple F p hs simpF i.rep
  SimpleClass.repOfIso _

variable (b : T) (neg : pivotalDimension ℂ p b = -1)
  (eb : F.obj b ≅ 𝟙_ E) (sqb : b ⊗ b ≅ 𝟙_ T)
  (surj : ∀ Y : E, Simple Y → ∃ X : T, Simple X ∧ Nonempty (F.obj X ≅ Y))
  (fiber : ∀ X Y : T, Simple X → Simple Y → Nonempty (F.obj X ≅ F.obj Y) →
    Nonempty (X ≅ Y) ∨ Nonempty (X ≅ Y ⊗ b))

include neg fiber in
theorem recognize_injective : Function.Injective (recognizeLabel F p hs simpF) := by
  intro i j h
  let e := (recognizeRep F p hs simpF i).symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫
    recognizeRep F p hs simpF j
  have dim : pivotalDimension ℂ (coverPivotal E) ((L).obj i.rep) =
      pivotalDimension ℂ (coverPivotal E) ((L).obj j.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover E)).symm
      (pivotalDimension_iso _ e)
  rw [recognize_dim, recognize_dim] at dim
  rcases fiber i.rep j.rep inferInstance inferInstance
      ⟨(SphericalCover.forget _).mapIso e⟩ with t | ⟨⟨t⟩⟩
  · simpa using (SimpleClass.of_eq_iff.mpr t : SimpleClass.of i.rep = SimpleClass.of j.rep)
  · have dim' : pivotalDimension ℂ p i.rep = pivotalDimension ℂ p (j.rep ⊗ b) :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := T)).symm (pivotalDimension_iso _ t)
    rw [dim, pivotalDimension_tensor, neg, mul_neg_one] at dim'
    have hn : pivotalDimension ℂ p j.rep ≠ 0 :=
      simple_quantumDimension_ne_zero (X := j.rep) ℂ (p.iso.app j.rep)
    exact (hn (by linear_combination dim' / 2)).elim

include neg eb sqb surj in
theorem recognize_surjective : Function.Surjective (recognizeLabel F p hs simpF) := by
  intro i
  let A := i.rep
  let : Simple A.obj := SphericalCover.simple_underlying comparison A
  obtain ⟨X,s,⟨e⟩⟩ := surj A.obj inferInstance
  have lift (Y : T) [Simple Y] (u : F.obj Y ≅ A.obj)
      (d : pivotalDimension ℂ p Y = pivotalDimension ℂ (coverPivotal E) A) :
      ∃ j, recognizeLabel F p hs simpF j = i := by
    let v : (L).obj Y ≅ A := SphericalCover.isoMk u
      (intertwines_of_dimension (A := (L).obj Y) (B := A) u
        ((recognize_dim F p hs simpF Y).trans d))
    let j := SimpleClass.of Y
    refine ⟨j, ?_⟩
    let t := recognizeRep F p hs simpF j ≪≫ (L).mapIso (SimpleClass.repOfIso Y) ≪≫ v
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr ⟨t⟩)).trans i.of_rep
  have d : quantumDimension ℂ (((L).obj X).lift.transport e).1.hom = pivotalDimension ℂ p X :=
    (((L).obj X).lift.dimension_transport e).trans (transportPivot_dimension F p X)
  rcases A.lift.eq_or_opposite (((L).obj X).lift.transport e) with h | h
  · rw [h] at d
    exact lift X e (d.symm.trans (coverPivotal_dimension E A).symm)
  · rw [h, NormalizedLift.dimension_opposite] at d
    let inv : IsTensorInvertible b := ⟨b, ⟨sqb⟩, ⟨sqb⟩⟩
    let := inv.isEquivalence_tensorRight
    let : Simple (X ⊗ b) := simple_obj (tensorRight b) X
    refine lift (X ⊗ b) ((μIso F X b).symm ≪≫ (e ⊗ᵢ eb) ≪≫ ρ_ A.obj) ?_
    rw [pivotalDimension_tensor, neg, mul_neg_one, ← d, neg_neg, coverPivotal_dimension]

include neg eb sqb surj fiber in
def recognizeLabels : SimpleClass T ≃ SimpleClass (Cover E) :=
  Equiv.ofBijective _ ⟨recognize_injective F p hs simpF b neg fiber,
    recognize_surjective F p hs simpF b neg eb sqb surj⟩

include neg eb sqb surj fiber in
theorem recognize_isEquivalence : (L).IsEquivalence :=
  SimpleClass.isEquivalence_of_simpleEquiv (k := ℂ) (L)
    (recognizeLabels F p hs simpF b neg eb sqb surj fiber)
    (fun i => (recognizeRep F p hs simpF i).symm)
    (split_of_isAlgClosed _ ℂ) (IsMultifusionCategory.semisimple ℂ) (IsMultifusionCategory.semisimple ℂ)

end CatLib.BalancedCover
