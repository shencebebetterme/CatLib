/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:27:11 +08:00
-/
/- SMatrixEquiv and its modularity criterion.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/
module

public import CatLib.Modular.RibbonEquiv
public import CatLib.TensorCategory.Ribbon.EquivalenceTransport
public import CatLib.FusionCategory.Grothendieck.RuleGradings

/-! # Transport of labelled ribbon matrices

One bijection transports the vacuum, the Hopf links and all the twist
eigenvalues. These operations work before testing modularity and require
no positivity hypothesis or embedding of the ground field in the complex numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  (r : RibbonStructure C) (s : RibbonStructure D)

/-- Match the labels of two ribbon fusion categories, the unit and the
unnormalized Hopf links. -/
structure SMatrixEquiv where
  labels : SimpleClass C ≃ SimpleClass D
  unit : labels (fusionUnitClass k) = fusionUnitClass k
  entry : ∀ i j, r.sMatrix k i j = s.sMatrix k (labels i) (labels j)

namespace SMatrixEquiv
variable {k r s} (e : SMatrixEquiv k r s)

omit [IsAlgClosed k] in
include e in
/-- Reindex both axes by the same bijection. This preserves the determinant. -/
theorem modular_iff : r.IsModular k ↔ s.IsModular k := by
  let := SimpleClass.fintype k C
  have h : r.sMatrix k = (s.sMatrix k).submatrix e.labels e.labels :=
    Matrix.ext e.entry
  rw [r.isModular_iff_det_ne_zero k, s.isModular_iff_det_submatrix_ne_zero k e.labels, h]

end SMatrixEquiv

/-- One bijection of simple labels preserving the vacuum, Hopf links and twists. -/
structure ModularDataEquiv extends SMatrixEquiv k r s where
  twist : ∀ i, twistScalar k r i = twistScalar k s (labels i)

namespace ModularDataEquiv

/-- A linear braided equivalence preserving the specified twists transports
all the modular data, including the vacuum. Neither ribbon need be positive. -/
def ofPreservesTwist (E : LinearBraidedEquivalence k C D)
    (h : TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ) : ModularDataEquiv k r s where
  labels := SimpleClass.equivOfEquivalence E.equiv
  unit := (PreservesFusionRules.of_tensor_equivalence k k E.equiv.functor).unit
  entry i j := (E.sMatrix_map (r := r) (s := s) h i j).symm
  twist i := (E.twistScalar_map (r := r) (s := s) h i).symm

def refl : ModularDataEquiv k r r where
  labels := Equiv.refl _
  unit := rfl
  entry _ _ := rfl
  twist _ := rfl

variable {k r s} (e : ModularDataEquiv k r s)

def symm : ModularDataEquiv k s r where
  labels := e.labels.symm
  unit := e.labels.symm_apply_eq.mpr e.unit.symm
  entry i j := by rw [e.entry, e.labels.apply_symm_apply, e.labels.apply_symm_apply]
  twist i := by rw [e.twist, e.labels.apply_symm_apply]

def trans {E : Type*} [Category* E] [BraidedFusionCategory k E] {t : RibbonStructure E}
    (f : ModularDataEquiv k s t) : ModularDataEquiv k r t where
  labels := e.labels.trans f.labels
  unit := by simp only [Equiv.trans_apply, e.unit, f.unit]
  entry i j := (e.entry i j).trans (f.entry _ _)
  twist i := (e.twist i).trans (f.twist _)

/-- The distinguished label equivalence induced by transport of ribbons. -/
def transport (E : LinearBraidedEquivalence k C D) (r : RibbonStructure C) :
    ModularDataEquiv k r (RibbonStructure.equivOfBraided E.equiv r) :=
  ofPreservesTwist k _ _ E (RibbonStructure.map_equivOfBraided E.equiv r)

omit [IsAlgClosed k] in
include e in
/-- Transport prescribed entries on arbitrary labels. The labels may
repeat, and the twist scalars are specified directly, without inversion. -/
theorem transport_entries {I : Type*} {p : I → SimpleClass C} {u : I}
    {S : Matrix I I k} {τ : I → k} (hu : p u = fusionUnitClass k)
    (hs : ∀ i j, r.sMatrix k (p i) (p j) = S i j)
    (ht : ∀ i, twistScalar k r (p i) = τ i) :
    e.labels (p u) = fusionUnitClass k ∧
    (∀ i j, s.sMatrix k (e.labels (p i)) (e.labels (p j)) = S i j) ∧
    ∀ i, twistScalar k s (e.labels (p i)) = τ i :=
  ⟨(congrArg e.labels hu).trans e.unit, fun i j => (e.entry _ _).symm.trans (hs i j),
    fun i => (e.twist _).symm.trans (ht i)⟩

end ModularDataEquiv
end CatLib
