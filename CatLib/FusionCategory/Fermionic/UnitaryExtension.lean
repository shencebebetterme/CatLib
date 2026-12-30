/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:37:18 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Extension
public import CatLib.FusionCategory.Unitarity.CondensationHilbert
public import CatLib.FusionCategory.Unitarity.DeligneHilbert
public import CatLib.FusionCategory.Witt.UnitaryModels

/-! # Dagger realizations of minimal modular extensions -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt GradedHilbert
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

theorem Extends.transport (h : Extends B X) (e : LinearBraidedEquivalence ℂ X.C Y.C) :
    Extends B Y := by
  obtain ⟨i,t⟩ := h
  let j : LinearBraidedEmbedding ℂ X.C Y.C :=
    { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
  exact ⟨i.trans j,(SuperWitt.isMinimalExtension_iff _).mpr
    (((SuperWitt.isMinimalExtension_iff _).mp t).trans (fusionGlobalFPDim_equivalence ℂ e.equiv))⟩

/-- A Hilbert presentation of the target realizes the same extension
and Witt class on a category carrying a compatible dagger. -/
theorem Extends.unitary_target (h : Extends B X) (x : Nonempty (UnitaryModel X.C)) :
    ∃ U : Witt.Model ℂ, HasUnitary U ∧ Extends B U ∧ classOf U = classOf X := by
  obtain ⟨U,u,⟨t⟩⟩ := X.unitaryModel_iff_exists_wittModel.mp x
  exact ⟨U,u,h.transport t,(Witt.of_equivalence (X := X) (Y := U) t).symm⟩

/-- If an extension arises by condensation, a Hilbert presentation of
the ambient tensor category suffices. The connected étale algebra need
not be supplied with a Q-system normalization. -/
theorem unitary_condensation (A : Z.C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (z : Nonempty (UnitaryModel Z.C)) (h : Extends B (Z.condense A ha)) :
    ∃ U : Witt.Model ℂ, HasUnitary U ∧ Extends B U ∧ classOf U = classOf Z := by
  rw [condensation Z A ha]
  exact h.unitary_target (LocalModules.unitaryModel ha z)

/-- Theorem 3.13 for arbitrary unitarizable inputs. The output carries
a compatible dagger and the prescribed class. -/
theorem Extends.unitary_shift (h : Extends B X)
    (x : Nonempty (UnitaryModel X.C)) (y : Nonempty (UnitaryModel Y.C))
    (f : Y.HasFermion) (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    ∃ U : Witt.Model ℂ, HasUnitary U ∧ Extends B U ∧ classOf U = classOf X + classOf Y := by
  obtain ⟨g,hg⟩ := f
  obtain ⟨A,ha,_,d⟩ := diagonal h (X.tensorProduct Y) g hg dy
  rw [(X.tensorProduct Y).add]
  exact unitary_condensation (Z := X.tensor Y) A.X ha (UnitaryModel.deligneProduct x y) d

end CatLib.Fermionic
