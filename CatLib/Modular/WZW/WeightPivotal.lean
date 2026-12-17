/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:53:03 +08:00
-/
module

public import CatLib.Modular.WZW.CartanNaturality
public import CatLib.HopfAlgebra.Quantum.WeightRigid

/-! # The pivotal tensor category of integrally graded WZW modules

The pivot acts by scalars on weight spaces. Double duality restores the
original integral grading, so the pivot isomorphism lifts to the category
with weight-preserving intertwiners. Its trace computes the same weight
character as in the underlying representation category.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)

/-- The specialized category with the contragredient actions on both duals. -/
abbrev weightTensorCategory : TensorCategory ℂ (t.WeightModules k) :=
  WeightModule.tensorCategory (t.quantumDatum k)

theorem pivot_preserves (X : t.WeightModules k) :
    X.p.Preserves X.p.dual.dual ((t.pivotal k).iso.hom.app X.obj) := by
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.V)
  intro i j h
  change X.p.basis.dualBasis.dualBasis.repr
    (Module.evalEquiv ℂ X.obj.V (X.obj.ρ (t.pivot k).val (X.p.basis i))) j ≠ 0 at h
  rw [t.pivot_action k (X.p.toral i), Basis.dualBasis_repr, Module.evalEquiv_apply,
    Module.Dual.eval_apply, map_smul, Basis.dualBasis_apply_self] at h
  have e : i = j := by
    by_contra ne
    simp [ne] at h
  rw [WeightBasis.dual_degree, WeightBasis.dual_degree, neg_neg, e]

/-- The action of the pivotal element followed by evaluation into the bidual. -/
def weightPivotIso (X : t.WeightModules k) : X ≅ (Xᘁ)ᘁ :=
  WeightModule.isoMk ((t.pivotal k).iso.app X.obj)
    ((WeightModule.mem_iff _).mpr (t.pivot_preserves k X))

/-- The group-like pivot gives a monoidal natural isomorphism on graded modules. -/
def weightPivotal : PivotalStructure (t.WeightModules k) where
  iso := NatIso.ofComponents (t.weightPivotIso k) (fun f =>
    WeightModule.hom_ext ((t.pivotal k).iso.hom.naturality f.val))
  tensor X Y := WeightModule.hom_ext ((t.pivotal k).tensor X.obj Y.obj)

variable {X : t.WeightModules k}

/-- Forgetting the grading preserves the pivotal trace. -/
theorem weightPivotalTrace_val (f : X ⟶ X) :
    ((t.weightPivotal k).leftTrace f).val = (t.pivotal k).leftTrace f.val := rfl

theorem weightPivotalTrace [Fintype X.Index] (f : X ⟶ X) :
    ((t.weightPivotal k).leftTrace f).val.hom.hom (1 : ℂ) =
      ∑ i, t.pivotPhase k (X.p.degree i) *
        X.p.basis.repr (f.val.hom.hom (X.p.basis i)) i :=
  t.pivotalTrace_weightBasis k X.p f.val

theorem weightPivotalDim (X : t.WeightModules k) [Fintype X.Index] :
    ((t.weightPivotal k).dim X).asHom.val.hom.hom (1 : ℂ) =
      ∑ i, t.pivotPhase k (X.p.degree i) :=
  t.pivotalDim_weightBasis k X.p

/-- The pivotal dimension on graded modules agrees with the WZW sine
product whenever the corresponding Weyl character identity holds. -/
theorem weightPivotalDim_eq_qdim [Fintype X.Index] (a : Weight t k)
    (h : t.HasWeylCharacter k X.p a) :
    ((t.weightPivotal k).dim X).asHom.val.hom.hom (1 : ℂ) = (a.qdim : ℂ) :=
  t.pivotalDim_eq_qdim k X.p a h

end CatLib.WZW.DynkinType
