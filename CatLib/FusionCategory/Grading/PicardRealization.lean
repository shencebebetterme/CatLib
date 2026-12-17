/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:54:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardRestriction
public import CatLib.FusionCategory.Grading.PicardClassification

/-!
# From balanced reassociations to fusion extensions

For a family `M_g` with universal bimodule products and compatible
reassociations, every scalar solution of the pentagon gives an actual
faithfully graded fusion category. Its neutral component is tensor
equivalent to `B`. A realization in the opposite direction forces the
pentagon by faithfulness.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G]
    {B H : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    [Category.{u} H] [Preadditive H] [Linear k H] {A : TensorReassociation H}
    {D : A.GradedStructure k G} {P : PicardMultiplication k G B}

namespace TensorReassociation.GradedStructure

/-- Once `j • α` satisfies the pentagon, the identity cochain suffices. -/
def Correction.afterRescale (j : D.Correction) : (D.rescaled j.val).Correction :=
  ⟨1, fun Z W X Y => by
    simpa only [rescale, rescaled, Pi.one_apply, one_smul] using j.property Z W X Y⟩

/-- A realization after two changes of scale realizes their product. -/
def FusionRealization.ofRescale [IsAlgClosed k] {a b : G → G → G → kˣ}
    (R : (D.rescaled a).FusionRealization b) : D.FusionRealization (b * a) where
  C := R.C
  grading := R.grading
  faithful := R.faithful
  F := R.F
  ff := R.ff
  preserves := R.preserves
  exhaustive := R.exhaustive
  μ := R.μ
  natural := R.natural
  associativity X Y Z := by
    simpa only [rescale, rescaled, Pi.mul_apply, mul_smul] using R.associativity X Y Z

end TensorReassociation.GradedStructure

namespace PicardMultiplication

/-- A change of the triple comparison leaves the binary product charts unchanged. -/
def Presentation.rescale (F : P.Presentation D) (s : G → G → G → kˣ) :
    P.Presentation (D.rescaled s) where
  equiv := F.equiv
  additive := F.additive
  linear := F.linear
  multiplication := F.multiplication

namespace CompatibleReassociation
variable {a : P.Reassociation} (h : P.CompatibleReassociation a)
    (j : (P.homogeneousGrading a).Correction)
    [IsAlgClosed k] [Finite G]

/-- The finite-sum completion of the corrected homogeneous tensor product. -/
abbrev system :=
  ((P.presentation a).rescale j.val).pieces (h.neutralTensor j) j.afterRescale

/-- The neutral marking `B ≌ C₁` of the constructed fusion category. -/
abbrev marking : B ≌ (h.system j).grading.Component 1 :=
  (((P.presentation a).rescale j.val).extensionData (h.neutralTensor j)).marking j.afterRescale

/-- Each piece is identified with the corresponding component, including all summands. -/
abbrev component (g : G) : (P.piece g).carrier ≌ (h.system j).grading.Component g :=
  ((P.presentation a).rescale j.val).pieceEquivalence (h.neutralTensor j) j.afterRescale g

/-- The functor from `M_g` into the total category. -/
abbrev inclusion (g : G) : (P.piece g).carrier ⥤ (h.system j).Total :=
  ((P.presentation a).rescale j.val).embed (h.neutralTensor j) j.afterRescale g

/-- The product on two included objects is the original relative product. -/
def multiplicationIso (g l : G) :
    (P.product g l).tensor.obj.toFunctor ⋙ h.inclusion j (g*l) ≅
      ((h.inclusion j g).prod (h.inclusion j l)) ⋙ tensor (h.system j).Total :=
  ((P.presentation a).rescale j.val).multiplicationIso (h.neutralTensor j) j.afterRescale g l

/-- Realize the actual, possibly unnormalized, cochain `j`. -/
def realization : (P.homogeneousGrading a).FusionRealization j.val := by
  let R := (((P.presentation a).rescale j.val).extensionData
    (h.neutralTensor j)).realization j.afterRescale
  have e : j.afterRescale.val * j.val = j.val := one_mul _
  exact e ▸ R.ofRescale

include h in
/-- For the prescribed product, the pentagon is the only remaining
condition for a given cochain to give a fusion realization. -/
theorem realizable_iff (s : G → G → G → kˣ) :
    Nonempty ((P.homogeneousGrading a).FusionRealization s) ↔
      ∀ Z, ((P.homogeneousGrading a).rescale s).PentagonAt Z :=
  ⟨fun ⟨R⟩ => R.pentagon, fun e => ⟨h.realization ⟨s,e⟩⟩⟩

include h in
/-- The fourth class of a scalar defect vanishes exactly when the
multiplication is realized in a faithfully graded fusion category. -/
theorem obstruction₄_eq_zero_iff_realizable {ω : G → G → G → G → kˣ}
    (d : (P.homogeneousGrading a).HasDefect ω) :
    d.obstruction₄ = 0 ↔ ∃ s, Nonempty ((P.homogeneousGrading a).FusionRealization s) := by
  simp only [d.obstruction₄_eq_zero_iff, h.realizable_iff]

end CompatibleReassociation
end PicardMultiplication
end CatLib
