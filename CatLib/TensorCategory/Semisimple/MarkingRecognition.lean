/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:40:22 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.MarkedGrothendieckRing
public import CatLib.FusionRing.CoordinateEquivalence
public import CatLib.TensorCategory.GroupRingCategorification

/-! # Recognition of a fixed based-ring marking

The labels and the fusion multiplicities recover the entire marked
Grothendieck ring. Neither a simple unit nor a finite set of labels
is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [SemisimpleMultitensorCategory k C]
    {I A : Type*} [Ring A] (B : BasedRingData I A)

local notation "ss" => SemisimpleMultitensorCategory.semisimple (k := k) (C := C)

/-- A labelling preserves the integral structure constants, with the
convention that the output simple labels the source of the Hom space. -/
def MatchesCoefficients (e : I ≃ SimpleClass C) : Prop :=
  ∀ i j l, B.coeff i j l = (Module.finrank k ((e l).rep ⟶ (e i).rep ⊗ (e j).rep) : ℤ)

variable [IsAlgClosed k]

/-- A prescribed numbering with the correct multiplication table determines
the based-ring identification. -/
def ofCoefficients (e : I ≃ SimpleClass C) (h : MatchesCoefficients k B e) :
    Categorification B k C := by
  let P := GrothendieckRing.semisimpleBasedRingData k ss
  have he (i j l : I) : B.coeff i j l = P.coeff (e i) (e j) (e l) :=
    (h i j l).trans ((GrothendieckRing.semisimpleCategorification (C := C) k).coeff_eq_finrank k
      (e i) (e j) (e l)).symm
  refine ⟨B.ringEquivOfCoefficients P e he, e, fun i => ?_⟩
  exact (B.ringEquivOfCoefficients_basis P e he i).trans
    (GrothendieckRing.compositionBasis_apply k (e i))

@[simp] theorem ofCoefficients_indices (e : I ≃ SimpleClass C) (h : MatchesCoefficients k B e) :
    (ofCoefficients k B e h).indices = e := rfl

/-- Categorifications in a given category correspond bijectively to the
labellings with the specified fusion multiplicities. -/
def coefficientsEquiv : Categorification B k C ≃
    {e : I ≃ SimpleClass C // MatchesCoefficients k B e} where
  toFun Q := ⟨Q.indices, Q.coeff_eq_finrank k⟩
  invFun e := ofCoefficients k B e.val e.property
  left_inv _ := ext_indices rfl
  right_inv _ := rfl

end CatLib.Categorification
