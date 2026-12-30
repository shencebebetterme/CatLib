/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:24:24 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionKernel
public import CatLib.TensorCategory.AlgebraAction
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # The stabilizer of the canonical algebra in the Drinfeld center

The canonical algebra is an isomorphism class, independent of the
right adjoint used to construct it. Its stabilizer is the group of
outer tensor autoequivalences. Under any fixed equivalence of centers,
tensor equivalence of the two base categories is detected by the orbit
of this class. All three statements hold for finite tensor categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory FusionCenter BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
attribute [local instance] centerRigid

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteTensorCategory k C]

/-- The isomorphism class of the image of the tensor unit under the
right adjoint of the forgetful functor from the center. -/
def canonicalAlgebraClass : Skeleton (Mon (Center C)) :=
  toSkeleton (TensorFunctor.inducedUnitAlgebra (finiteAdjunction k C).2)

theorem canonicalAlgebraClass_eq {I : C ⥤ Center C} (a : Center.forget C ⊣ I) :
    canonicalAlgebraClass k C = toSkeleton (TensorFunctor.inducedUnitAlgebra a) := by
  have h : (linearMapEquivalence (k := k) (𝟭 C)).Isomorphic LinearBraidedEquivalence.refl :=
    of_eq_iff.mp (induce_id k)
  rw [← LinearBraidedEquivalence.refl_algebraClasses (k := k) (canonicalAlgebraClass k C),
    ← h.algebraClasses, canonicalAlgebraClass, LinearBraidedEquivalence.algebraClasses_of]
  exact congr_toSkeleton_of_iso (canonicalIsoOfAdjunction (𝟭 C) (finiteAdjunction k C).2 a)

variable [IsAlgClosed k]

section
variable {k C} {B : Type*} [Category* B] [FiniteTensorCategory k B]
  (E : LinearBraidedEquivalence k (Center B) (Center C))

/-- The specified center equivalence is induced exactly when it
identifies the two canonical algebra classes. -/
theorem map_canonicalAlgebraClass_iff :
    E.algebraClasses (canonicalAlgebraClass k B) = canonicalAlgebraClass k C ↔
      ∃ (P : B ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
        E.Isomorphic (linearMapEquivalence P) := by
  rw [canonicalAlgebraClass, canonicalAlgebraClass, LinearBraidedEquivalence.algebraClasses_of,
    toSkeleton_eq_toSkeleton_iff]
  exact induction_image (finiteAdjunction k B).2 E (finiteAdjunction k C).2

/-- The base categories are tensor equivalent if and only if some
braided equivalence of centers identifies the two canonical algebras. -/
theorem tensor_iff_canonical :
    TensorCategory.IsTensorEquivalent k B C ↔
      ∃ F : LinearBraidedEquivalence k (Center B) (Center C),
        F.algebraClasses (canonicalAlgebraClass k B) = canonicalAlgebraClass k C := by
  constructor
  · rintro ⟨P, m, h, e⟩
    let := h.additive
    let := h.linear
    exact ⟨linearMapEquivalence P, (map_canonicalAlgebraClass_iff _).mpr
      ⟨P, m, e, h.additive, h.linear, MonoidallyIsomorphic.refl _⟩⟩
  · rintro ⟨F, t⟩
    obtain ⟨P, m, e, d, l, _⟩ := (map_canonicalAlgebraClass_iff F).mp t
    exact ⟨P, m, IsFaithfulExactLinear.of_isEquivalence P, e⟩

/-- Under a fixed equivalence of centers, the orbit of the canonical
algebra detects tensor equivalence of the original categories. -/
theorem tensor_iff_canonical_orbit :
    TensorCategory.IsTensorEquivalent k B C ↔
      canonicalAlgebraClass k C ∈ MulAction.orbit (BraidedAutEquivClass k (Center C))
        (E.algebraClasses (canonicalAlgebraClass k B)) := by
  rw [transported_algebra_orbit, tensor_iff_canonical]

/-- A common braided target, for instance the center of a third category
in the Morita class, detects tensor equivalence through algebra orbits. -/
theorem tensor_iff_common_orbit {A : Type*} [Category* A] [MonoidalCategory A]
    [BraidedCategory A] [Preadditive A] [Linear k A]
    (F : LinearBraidedEquivalence k (Center B) A)
    (G : LinearBraidedEquivalence k (Center C) A) :
    TensorCategory.IsTensorEquivalent k B C ↔
      G.algebraClasses (canonicalAlgebraClass k C) ∈ MulAction.orbit (BraidedAutEquivClass k A)
        (F.algebraClasses (canonicalAlgebraClass k B)) := by
  rw [common_algebra_orbit, tensor_iff_canonical]

end

/-- The induction subgroup is exactly the stabilizer of the canonical algebra. -/
theorem canonical_stabilizer :
    (inductionHom k C).range =
      MulAction.stabilizer (BraidedAutEquivClass k (Center C)) (canonicalAlgebraClass k C) := by
  ext a
  refine Quotient.inductionOn a fun E => ?_
  change of E ∈ _ ↔ E.algebraClasses (canonicalAlgebraClass k C) = canonicalAlgebraClass k C
  rw [of_mem_inductionHom_range, map_canonicalAlgebraClass_iff]

/-- The stabilizer is canonically the group of outer tensor autoequivalences. -/
def outerEquivStabilizer :
    TensorAutEquivClass k C ⧸ (innerHom k C).range ≃*
      MulAction.stabilizer (BraidedAutEquivClass k (Center C)) (canonicalAlgebraClass k C) :=
  (outerEquivInduction k C).trans (MulEquiv.subgroupCongr (canonical_stabilizer k C))

end CatLib.CentralEnd
