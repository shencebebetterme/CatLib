/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:37:18 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Extension
public import CatLib.FusionCategory.Unitarity.Boson
public import CatLib.FusionCategory.Unitarity.Deligne
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import CatLib.FusionCategory.UnitaryCondensation
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Witt.LocalPositivity
public import CatLib.FusionCategory.Witt.ProductPositivity
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization

/-! # Dagger realizations of minimal modular extensions -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

/-- Compatibility with the existing fusion and braiding data on the model.
Every such braiding is automatically unitary. -/
def HasUnitary (X : Witt.Model ℂ) : Prop :=
  ∃ _c : CStarCategory X.C, UnitaryMonoidalCategory X.C

theorem unitary_model {C : Type 1} [Category.{0} C] [UnitaryFusionCategory C]
    [BraidedCategory C] (e : LinearBraidedEquivalence ℂ C X.C) :
    ∃ U : Witt.Model ℂ, HasUnitary U ∧ Nonempty (LinearBraidedEquivalence ℂ X.C U.C) := by
  let n := X.nd.of_equivalence e.symm.equiv.functor
  exact ⟨Witt.ofCategory ℂ C n,⟨inferInstanceAs (CStarCategory C),
    inferInstanceAs (UnitaryMonoidalCategory C)⟩,⟨e.symm⟩⟩

theorem HasUnitary.tensor (x : HasUnitary X) (y : HasUnitary Y) : HasUnitary (X.tensor Y) := by
  obtain ⟨c,u⟩ := x
  obtain ⟨d,v⟩ := y
  let := UnitaryFusionCategory.ofExisting X.C
  let := UnitaryFusionCategory.ofExisting Y.C
  let t := DeligneTensorProduct.unitaryProduct X.C Y.C
  exact ⟨t.cstar,t.unitaryMonoidal⟩

theorem Extends.transport (h : Extends B X) (e : LinearBraidedEquivalence ℂ X.C Y.C) :
    Extends B Y := by
  obtain ⟨i,t⟩ := h
  let j : LinearBraidedEmbedding ℂ X.C Y.C :=
    { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
  exact ⟨i.trans j,(SuperWitt.isMinimalExtension_iff _).mpr
    (((SuperWitt.isMinimalExtension_iff _).mp t).trans (fusionGlobalFPDim_equivalence ℂ e.equiv))⟩

theorem positive_equivalence (e : LinearBraidedEquivalence ℂ X.C Y.C)
    (p : IsPseudoUnitary X.C) : IsPseudoUnitary Y.C := by
  obtain ⟨s,h⟩ := p
  refine ⟨fun j => drinfeldIso j.rep,?_⟩
  rw [← categoricalDimOfIso_equivalence ℂ s _ e.equiv,h,fusionGlobalFPDim_equivalence ℂ e.equiv]

/-- Realize the same extension class with a unitary braided target by
taking local dagger modules over a normalized Q-system. -/
theorem unitary_condensation [CStarCategory Z.C] [UnitaryMonoidalCategory Z.C]
    (A : Z.C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (q : IsNormalizedQSystem A) (h : Extends B (Z.condense A ha)) :
    ∃ U : Witt.Model ℂ, HasUnitary U ∧ Extends B U ∧ classOf U = classOf Z ∧
      (IsPseudoUnitary Z.C → IsPseudoUnitary U.C) := by
  let := UnitaryFusionCategory.ofExisting Z.C
  let := ha.1.1
  let := q.localUnitaryFusion Unitary.automatic_braiding ha.2
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  let e : LinearBraidedEquivalence ℂ q.localDaggerModules.FullSubcategory (Z.condense A ha).C :=
    { equiv := q.localDaggerEquivalence
      braided := q.localEquivalenceBraided
      additive := {map_add := by intros; rfl}
      linear := {map_smul := by intros; rfl} }
  obtain ⟨U,u,⟨t⟩⟩ := unitary_model (X := Z.condense A ha) e
  exact ⟨U,u,h.transport t,(Witt.of_equivalence (X := Z.condense A ha) (Y := U) t).symm.trans
    (condensation Z A ha).symm,fun pu => positive_equivalence (X := Z.condense A ha) (Y := U) t
      (LocalModules.pseudoUnitary A ha pu)⟩

/-- Theorem 3.13, with a unitary structure on the resulting extension. -/
theorem Extends.unitary_shift (h : Extends B X) (x : HasUnitary X) (y : HasUnitary Y)
    (f : Y.HasFermion) (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    ∃ U : Witt.Model ℂ, HasUnitary U ∧ Extends B U ∧ classOf U = classOf X + classOf Y ∧
      (IsPseudoUnitary X.C → IsPseudoUnitary Y.C → IsPseudoUnitary U.C) := by
  suffices ∀ Z, Witt.Product X Y Z → HasUnitary Z →
      ∃ U : Witt.Model ℂ, HasUnitary U ∧ Extends B U ∧ classOf U = classOf X + classOf Y ∧
      (IsPseudoUnitary X.C → IsPseudoUnitary Y.C → IsPseudoUnitary U.C) from
    this _ (X.tensorProduct Y) (x.tensor y)
  rintro Z p ⟨c,t⟩
  let := UnitaryFusionCategory.ofExisting Z.C
  obtain ⟨g,hg⟩ := f
  obtain ⟨A,ha,q,_,d⟩ := diagonal_with h p g hg dy (fun A => IsNormalizedQSystem A.X)
    (fun _ _ e b n => BosonAlgebra.normalized_etale e b n)
  obtain ⟨U,u,r,l,w⟩ := unitary_condensation (Z := Z) A.X ha q d
  exact ⟨U,u,r,l.trans p.add.symm,fun a b => w (p.pseudoUnitary a b)⟩

end CatLib.Fermionic
