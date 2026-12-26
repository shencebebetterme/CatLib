/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Müger centre of the Drinfeld centre of a fusion category is trivial; the centre of a
spherical fusion category of nonzero dimension is modular, of dimension the square, with Gauss
sums the dimension of the category.
-/
public import CatLib.TensorCategory.Center.Averaging.TrivialMugerCenter
public import CatLib.TensorCategory.Center.PivotalCategory
public import CatLib.TensorCategory.Center.Regular
public import CatLib.TensorCategory.ModifiedTrace.TwistedDuality
public import CatLib.TensorCategory.PivotalTwistModular
public import CatLib.TensorCategory.GaussSum

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The Müger centre of the Drinfeld centre of a fusion category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe w v u

namespace CatLib.TensorCategory

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C]

/-- **The Müger centre of the Drinfeld centre of a fusion category is trivial.** Over an
algebraically closed field, every transparent object of the Drinfeld centre of a fusion
category is a finite direct sum of copies of the unit object. -/
theorem hasTrivialMugerCenter_of_isFusion (hC : AdmitsFusion k C) :
    HasTrivialMugerCenter (DrinfeldCenter C) := by
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  exact hasTrivialMugerCenter_of_isSplitSemisimple (isSplitSemisimple_out k hC)
    (SimpleClass.of (𝟙_ C)) (SimpleClass.rep_iso (𝟙_ C)).some

variable [PivotalStructure C] [TraceSpherical C]

/-- The Drinfeld centre of a spherical fusion category of nonzero dimension over an
algebraically closed field has finitely many isomorphism classes of simple objects. -/
theorem finite_simpleClass (hC : AdmitsFusion k C)
    (hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0) :
    Finite (SimpleClass (DrinfeldCenter C)) := by
  have := isFusion_of_isFusion k hC hdim
  exact SimpleClass.finite_of_admits k (DrinfeldCenter C)

/-- **The dimension of the Drinfeld centre.** Let `C` be a spherical fusion category over an
algebraically closed field whose dimension `dim C`, the sum of the squares of the dimensions of
its simple objects, one from each isomorphism class, is not zero. Then the dimension of the
Drinfeld centre of `C`, for the pivotal structure inherited from `C`, is `(dim C)²` (Müger,
*From subfactors to categories and topology II*, Theorem 1.2 (v)). -/
theorem categoryDim_eq_sq (hC : AdmitsFusion k C)
    (hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0) :
    ChosenPivotal.categoryDim k (fun a : SimpleClass (DrinfeldCenter C) => a.rep) =
      ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ^ 2 := by
  have hZ : AdmitsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) := finite_simpleClass k hC hdim
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  unfold ChosenPivotal.categoryDim
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hY := isSplitSemisimple_out k hZ
  have hY0 : ∀ a : SimpleClass (DrinfeldCenter C), 𝟙 a.rep ≠ 0 := fun a =>
    SimpleClass.id_out_ne_zero a
  have key := CenterInduction.sum_sq_scalarDim_center (k := k) (AdmitsTensor.unit_scalars (k := k) (C := C))
    (isSplitSemisimple_out k hC) (fun i => SimpleClass.id_out_ne_zero i)
    (fun a : SimpleClass (DrinfeldCenter C) => a.rep) hY hY0
  rw [← key]
  exact Finset.sum_congr rfl fun a _ => by rw [scalarDim_eq_forget]; rfl

/-- The dimension of the Drinfeld centre of a spherical fusion category of nonzero dimension
over an algebraically closed field is not zero (Müger, Theorem 1.2 (iii)). -/
theorem categoryDim_ne_zero (hC : AdmitsFusion k C)
    (hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0) :
    ChosenPivotal.categoryDim k (fun a : SimpleClass (DrinfeldCenter C) => a.rep) ≠ 0 := by
  rw [categoryDim_eq_sq k hC hdim]
  exact pow_ne_zero 2 hdim

/-- **The Drinfeld centre of a spherical fusion category is modular.** Let `C` be a spherical
fusion category of nonzero dimension over an algebraically closed field. Then the Drinfeld
centre of `C`, with its braiding and the twist of the pivotal structure inherited from `C`, is a
modular category (Müger, Theorem 1.2 (iv)). -/
theorem isModular_pivotalTwist (hC : AdmitsFusion k C)
    (hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0) :
    IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := by
  have hZ : AdmitsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  exact (isModular_pivotalTwist_iff_categoryDim k).2
    ⟨categoryDim_ne_zero k hC hdim, hasTrivialMugerCenter_of_isFusion k hC⟩

end DrinfeldCenter

namespace DrinfeldCenter

/-! ### Gauss sums -/

section Gauss

attribute [local instance] CatLib.TensorCategory.centerPreadditive CatLib.TensorCategory.centerLinear
  ChosenPivotal.leftDualPairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [HasFiniteBiproducts C] {ι : Type*} [Fintype ι] {X : ι → C}

variable (k) [PivotalStructure C]

variable [IsAlgClosed k] [TraceSpherical C]

end Gauss

section GaussValue

attribute [local instance] CatLib.TensorCategory.centerPreadditive CatLib.TensorCategory.centerLinear
  ChosenPivotal.leftDualPairing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable [RigidCategory C] [PivotalStructure C] {ι : Type*} [Fintype ι] (X : ι → C)

variable [IsAlgClosed k] [TraceSpherical C]

end GaussValue

end DrinfeldCenter

end CatLib.TensorCategory
