/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:29:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.BalancedClassification
public import CatLib.FusionCategory.Grading.PicardRepresentatives
public import CatLib.FusionCategory.Grading.PicardTensorator

/-!
# Brauer–Picard data and faithful fusion gradings

The input consists of invertible bimodule classes `c g`. The first obstruction
allows one to choose the universal products up to balanced reassociation.
For those products the second obstruction tests existence of a pentagon.
The resulting data construct a graded fusion category with marked neutral
component. Conversely every faithful grading is recovered in this way.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Theorems 1.3, 8.4, 8.5, 8.8 and 8.9.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

namespace PicardMultiplication
variable {P : PicardMultiplication k G B}

/-- The vanishing test for the products themselves requires no choice
of triple comparison on the right hand side. -/
theorem obstruction₄_eq_zero_iff_coherent (w : P.HasReassociation) :
    P.obstruction₄ w = 0 ↔ Nonempty P.CoherentReassociation :=
  w.choose_spec.nonempty_coherent_iff.symm

end PicardMultiplication

namespace InvertibleBimoduleClass
variable (c : G → InvertibleBimoduleClass.{u+1,u} k B B)

/-- A system of universal products and genuine balanced associators
satisfying the pentagon, on representatives of `c`. -/
structure Extension where
  products : PicardMultiplication k G B
  represents : products.classOf = c
  associator : products.CoherentReassociation

namespace Extension
variable {c}

/-- A fourth obstruction can be tested separately for every choice of
associative products, before requiring any pentagon. -/
theorem nonempty_iff :
    Nonempty (Extension c) ↔ ∃ P : PicardMultiplication k G B, P.classOf = c ∧
      ∃ w : P.HasReassociation, P.obstruction₄ w = 0 := by
  constructor
  · rintro ⟨⟨P,e,a⟩⟩
    exact ⟨P,e,a.property.1.hasReassociation,
      (PicardMultiplication.obstruction₄_eq_zero_iff_coherent _).mpr ⟨a⟩⟩
  · rintro ⟨P,e,w,v⟩
    obtain ⟨a⟩ := (PicardMultiplication.obstruction₄_eq_zero_iff_coherent w).mp v
    exact ⟨⟨P,e,a⟩⟩

variable [IsAlgClosed k] [Finite G] (X Y : Extension c)

/-- The homogeneous system, its finite sums, and the resulting grading. -/
abbrev system := X.associator.property.1.system X.associator.identityCorrection

/-- The prescribed base `B` is identified monoidally with the neutral component. -/
abbrev marking : B ≌ X.system.grading.Component 1 :=
  X.associator.property.1.marking X.associator.identityCorrection

/-- The linear equivalence from `M_g` to the full component of degree `g`. -/
abbrev component (g : G) : (X.products.piece g).carrier ≌ X.system.grading.Component g :=
  X.associator.property.1.component X.associator.identityCorrection g

/-- The actual tensor product on two homogeneous objects computes the prescribed pairing. -/
abbrev multiplicationIso (g h : G) :=
  X.associator.property.1.multiplicationIso X.associator.identityCorrection g h

/-- The neutral embedding into the homogeneous system. -/
abbrev neutralFunctor := X.associator.property.1.neutralFunctor X.associator.identityCorrection

/-- Equivalence over `B` can be tested before passing to finite sums.
The triangle of neutral embeddings commutes by a monoidal isomorphism. -/
theorem classification_over :
    (∃ e : X.system.grading.GradedEquivalence Y.system.grading,
      ∃ i : X.neutralFunctor ⋙ X.system.inclusion ⋙ e.equiv.functor ≅
        Y.neutralFunctor ⋙ Y.system.inclusion, i.hom.IsMonoidal) ↔
    (∃ p : X.system.Comparison Y.system,
      ∃ i : X.neutralFunctor ⋙ p.equiv.functor ≅ Y.neutralFunctor, i.hom.IsMonoidal) :=
  X.associator.property.1.classification_over X.associator.identityCorrection
    Y.associator.property.1 Y.associator.identityCorrection

end Extension

end InvertibleBimoduleClass

namespace FusionGrading
attribute [local instance] neutralFusionCategory
variable [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (γ : FusionGrading k C G) (hf : γ.IsFaithful)

/-- Extract the full multiplication and pentagon from a faithful grading. -/
def brauerPicardExtension : InvertibleBimoduleClass.Extension (γ.componentClass hf) where
  products := γ.picardMultiplication hf
  represents := rfl
  associator := ⟨γ.picardReassociation hf,γ.picardReassociation_compatible hf,γ.picardPentagon hf⟩

/-- Every faithful fusion grading is realized by its Brauer–Picard data,
up to an actual graded linear tensor equivalence. -/
def brauerPicardReconstruction [Finite G] :
    (γ.brauerPicardExtension hf).system.grading.GradedEquivalence γ :=
  γ.balancedReconstruction hf

end FusionGrading
end CatLib
