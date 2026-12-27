/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:40:13 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import CatLib.FusionCategory.FusionMultiplicity.Presentation
public import CatLib.FusionCategory.FusionMultiplicity.Products
public import CatLib.FusionCategory.FusionMultiplicity.TensorComparison
public import CatLib.FusionCategory.Grothendieck.FusionRing
public import CatLib.Models.GradedVec.LineDecomposition

/-! # Constructing a graded presentation from tensor multiplicities

The fibre of `SimpleClass.multiplicities e` at `c` is the space of maps out
of `(e c).rep`. For a tensor product of simple representatives, its dimension
is precisely the number of slots in the corresponding channel. Identifying
the fibres and then extending by bilinearity supplies the tensor comparisons.
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CatLib

universe u

/-- The inverse multiplicity equivalence takes the homogeneous line `line k i`
to the chosen representative of the simple class `e i`. -/
def SimpleClass.gradedEquivalenceLineIso {k I : Type u} [Field k] [Finite I] {C : Type*}
    [Category.{u} C] [Abelian C] [Linear k C] [LocallyFinite k C]
    (e : I ≃ SimpleClass C) (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X) (i : I) :
    (gradedEquivalence e split ss).inverse.obj (GradedVec.line k i) ≅ (e i).rep :=
  let E := gradedEquivalence e split ss
  E.inverse.mapIso (multiplicitiesRepIso e split i).symm ≪≫ (E.unitIso.app _).symm

namespace FusionMultiplicity.Rules

variable {I : Type z} {M : Type} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  (N : Rules I M) (k : Type z) [Field k] {C : Type*} [Category.{z} C] [FusionCategory k C]
  (e : I ≃ SimpleClass C) (split : IsSplit k C)
  (hunit : e N.unit = fusionUnitClass (C := C) k)
  (hmul : ∀ a b c : I, fusionMultiplicity k (e a).rep (e b).rep (e c).rep =
    Fintype.card {m : M // N.allows a b c m})

/-- The multiplicity spaces of `(e a).rep ⊗ (e b).rep` form the graded tensor
product of lines in degrees `a` and `b`. -/
def multiplicitiesTensorIso (a b : I) :
    (SimpleClass.multiplicities (k := k) e).obj ((e a).rep ⊗ (e b).rep) ≅
      N.tensor (GradedVec.line k a) (GradedVec.line k b) :=
  GradedVec.isoOfFiberFinrankEq _ _ fun c =>
    (hmul a b c).trans ((N.line_multiplicity (k := k) a b c).symm.trans
      (homFromLine c _).finrank_eq)

/-- A labelling of the simple classes respecting the unit and tensor multiplicities
presents `C` on graded spaces. No associator coefficients have to be chosen. -/
def presentationOfSimples : N.Presentation k C := by
  let ss := IsMultifusionCategory.semisimple (C := C) (k := k)
  let E := SimpleClass.gradedEquivalence e split ss
  let : E.functor.Linear k := inferInstanceAs ((SimpleClass.multiplicities (k := k) e).Linear k)
  let F := E.inverse
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  let : F.Linear k := inferInstanceAs (E.inverse.Linear k)
  let u (i : I) : F.obj (GradedVec.line k i) ≅ (e i).rep :=
    SimpleClass.gradedEquivalenceLineIso e split ss i
  let unit : (e N.unit).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep hunit) ≪≫ fusionUnitClassRepIso k
  let v (a b : I) : F.obj (GradedVec.line k a) ⊗ F.obj (GradedVec.line k b) ≅
      F.obj (N.tensor (GradedVec.line k a) (GradedVec.line k b)) :=
    (u a ⊗ᵢ u b) ≪≫ E.unitIso.app _ ≪≫ F.mapIso (N.multiplicitiesTensorIso k e hmul a b)
  let μ := N.comparisonOfLines F v
  exact {
    equivalence := E.symm
    linear := inferInstanceAs (F.Linear k)
    unitIso := unit.symm ≪≫ (u N.unit).symm
    tensorIso := fun X Y => (μ.app X).app Y
    naturality := N.comparison_naturality F μ }

/-- The presentation constructed from `e` realizes its labelling on every simple line. -/
def presentationOfSimplesLineIso (i : I) :
    (N.presentationOfSimples k e split hunit hmul).equivalence.functor.obj (GradedVec.line k i) ≅
      (e i).rep :=
  SimpleClass.gradedEquivalenceLineIso e split (IsMultifusionCategory.semisimple (k := k)) i

omit [Fintype I] in
include hmul in
/-- Preserving the tensor multiplicities forces the unit label. In the product
of `N.unit` with the label of the tensor unit, the latter occurs as a summand. -/
theorem unit_eq_of_multiplicities : e N.unit = fusionUnitClass (C := C) k := by
  let b := e.symm (fusionUnitClass (C := C) k)
  have hb : e b = fusionUnitClass (C := C) k := e.apply_symm_apply _
  let u : (e b).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep hb) ≪≫ fusionUnitClassRepIso k
  have pos : 0 < fusionMultiplicity k (e N.unit).rep (e b).rep (e b).rep := by
    rw [hmul]
    exact Fintype.card_pos_iff.mpr ⟨N.unitSlot, by simp [N.unit_left]⟩
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let q : (e N.unit).rep ⊗ (e b).rep ≅ (e N.unit).rep :=
    (Iso.refl _ ⊗ᵢ u) ≪≫ ρ_ _
  exact (SimpleClass.eq_of_nonzero_to_iso_rep q f hf).symm.trans hb

/-- A table of tensor multiplicities suffices to construct a graded presentation
of a split fusion category, including the comparison at `N.unit`. -/
def presentationOfMultiplicities : N.Presentation k C :=
  N.presentationOfSimples k e split (N.unit_eq_of_multiplicities k e hmul) hmul

end FusionMultiplicity.Rules
end CatLib
