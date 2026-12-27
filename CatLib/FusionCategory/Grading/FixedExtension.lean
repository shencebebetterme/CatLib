/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:39:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedClasses
public import CatLib.FusionCategory.Grading.ProductEquivalence

/-!
# Brauer–Picard classification on a fixed fusion category

The representatives on the right all have the prescribed category B as
their regular piece. The comparison relation is a graded equivalence
on homogeneous objects equipped with a monoidal identification over B.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8, and quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory PicardMultiplication
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable (k G : Type u) [Field k] [Group G] (B : Type (u+1)) [Category.{u} B] [FusionCategory k B]

/-- Actual extension data over B, including the component class function. -/
abbrev FixedExtension :=
  Σ c : G → InvertibleBimoduleClass.{u+1,u} k B B, InvertibleBimoduleClass.Extension c

variable [IsAlgClosed k] [Finite G]

namespace FixedExtension
variable {k G B} (X Y : FixedExtension k G B)

/-- Regard an extension over B as marked by the identity tensor equivalence. -/
def markedData : MarkedBrauerPicardData k G B where
  data := ⟨⟨B⟩,X.1,X.2⟩
  baseEquiv := CategoryTheory.Equivalence.refl
  additive := inferInstanceAs (𝟭 B).Additive
  linear := inferInstanceAs ((𝟭 B).Linear k)
  monoidal := inferInstanceAs (𝟭 B).Monoidal

/-- Realization by adjoining finite sums across degrees. -/
abbrev realize : MarkedModel k G B := X.markedData.realize

/-- The class functions may initially differ. Only the homogeneous
systems and their markings are used to test equivalence. -/
def Equivalent : Prop :=
  ∃ p : X.2.system.Comparison Y.2.system,
    MonoidallyIsomorphic (X.2.neutralFunctor ⋙ p.equiv.functor) Y.2.neutralFunctor

omit [Finite G] in
theorem neutral : MonoidallyIsomorphic X.markedData.neutral X.2.neutralFunctor :=
  ⟨X.2.neutralFunctor.leftUnitor, inferInstanceAs X.2.neutralFunctor.leftUnitor.hom.IsMonoidal⟩

theorem realize_eq_iff : X.realize.classOf = Y.realize.classOf ↔ X.Equivalent Y := by
  rw [realize,realize,MarkedBrauerPicardData.realize_eq_iff]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p, ((X.neutral.whiskerRight p.equiv.functor).symm.trans h).trans Y.neutral⟩
  · rintro ⟨p,h⟩
    exact ⟨p, ((X.neutral.whiskerRight p.equiv.functor).trans h).trans Y.neutral.symm⟩

/-- Restrict scalars on every component, then replace the neutral component
by the regular bimodule over the original base. -/
theorem normalize (Y : MarkedBrauerPicardData k G B) :
    ∃ X : FixedExtension k G B, X.realize.classOf = Y.realize.classOf := by
  let Q := Y.data.extension.products
  let b := Y.data.extension.associator
  obtain ⟨P,j,hj⟩ := Rebase.exists_marked Y.baseEquiv.functor Q
  let a := j.coherent b
  let X : FixedExtension k G B := ⟨P.classOf,⟨P,rfl,a⟩⟩
  have w : j.map.Intertwines a.val b.val := j.intertwines_pull b.val
  let c := j.map.piecesComparison w
  have h : MonoidallyIsomorphic (X.2.neutralFunctor ⋙ c.equiv.functor) Y.neutral :=
    j.marked hj w
  refine ⟨X,(X.markedData.realize_eq_iff Y).mpr ?_⟩
  exact ⟨c,(X.neutral.whiskerRight c.equiv.functor).trans h⟩

/-- Every marked model is represented by data whose base is exactly B. -/
theorem exists_extract (M : MarkedModel k G B) :
    ∃ X : FixedExtension k G B, X.realize.classOf = M.classOf := by
  obtain ⟨Y,_,h⟩ := MarkedBrauerPicardData.exists_extract M
  obtain ⟨X,g⟩ := normalize Y
  exact ⟨X,g.trans h⟩

variable (k G B)

def equivalence : Setoid (FixedExtension k G B) where
  r := Equivalent
  iseqv := {
    refl X := (X.realize_eq_iff X).mp rfl
    symm := fun {X Y} h => (Y.realize_eq_iff X).mp ((X.realize_eq_iff Y).mpr h).symm
    trans := fun {X Y Z} h t => (X.realize_eq_iff Z).mp
      (((X.realize_eq_iff Y).mpr h).trans ((Y.realize_eq_iff Z).mpr t)) }

abbrev Classes := Quotient (equivalence k G B)

def realizeEquiv : Classes k G B ≃ MarkedModel.Classes k G B := by
  let f : Classes k G B → MarkedModel.Classes k G B :=
    Quotient.lift (fun X => X.realize.classOf) (fun X Y => (X.realize_eq_iff Y).mpr)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun X Y h => Quotient.sound ((X.realize_eq_iff Y).mp h)
  · intro y
    refine Quotient.inductionOn y fun M => ?_
    obtain ⟨X,h⟩ := exists_extract M
    exact ⟨Quotient.mk _ X,h⟩

end FixedExtension

/-- The algebraic classification using only bimodules over the prescribed base. -/
def fixedBrauerPicardClassification :
    MarkedModel.Classes k G B ≃ FixedExtension.Classes k G B :=
  (FixedExtension.realizeEquiv k G B).symm

@[simp] theorem fixedBrauerPicardClassification_symm_mk (X : FixedExtension k G B) :
    (fixedBrauerPicardClassification k G B).symm (Quotient.mk _ X) = X.realize.classOf := rfl

end CatLib.FusionGrading
