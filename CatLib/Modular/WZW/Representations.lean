/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:11:28 +08:00
-/
module

public import CatLib.Modular.WZW.DividedPowers
public import CatLib.HopfAlgebra.Quantum.WeightBasis
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Finite-dimensional modules over the WZW specialization

The unrestricted ambient category of finite-dimensional modules over the
specialized divided-power Hopf algebra is a rigid, locally finite tensor
category. Within it, the objects admitting a homogeneous integral weight
basis are closed under tensor product. This condition remembers degrees
that the toral eigenvalues alone cannot distinguish at a root of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
variable (t : DynkinType) (k : ℕ)

/-- Finite-dimensional representations of the divided-power Hopf algebra. -/
abbrev Representations := FiniteModuleRep ℂ (t.restricted k)

/-- The ambient tensor category, with dual actions from the antipode
and its inverse. -/
abbrev representationCategory : TensorCategory ℂ (t.Representations k) :=
  FiniteModuleRep.tensorCategory (t.restricted_hasBijectiveAntipode k)

/-- Restriction to the ordinary Drinfeld–Jimbo algebra forgets the higher divided powers. -/
abbrev ordinary : t.Representations k ⥤ FiniteModuleRep ℂ (U (t.quantumDatum k)) :=
  FiniteModuleRep.restrict ℂ (t.toRestrictedBialgHom k).toAlgHom

instance ordinaryMonoidal : (t.ordinary k).Monoidal :=
  FiniteModuleRep.restrictMonoidal ℂ (t.toRestrictedBialgHom k)

/-- Objects admitting an integral grading compatible with all divided powers.
The chosen basis is existential and does not form part of the object. -/
def graded : ObjectProperty (t.Representations k) :=
  fun X => ∃ α : Type, Nonempty (WeightBasis (t.quantumDatum k) X α)

instance gradedMonoidal : (t.graded k).IsMonoidal where
  prop_unit := ⟨Unit, ⟨WeightBasis.unit _⟩⟩
  prop_tensor _ _ h g := by
    obtain ⟨α,⟨p⟩⟩ := h
    obtain ⟨β,⟨q⟩⟩ := g
    exact ⟨α × β, ⟨p.tensor q⟩⟩

/-- The full monoidal subcategory of representations admitting integral weights. -/
abbrev GradedRep := (t.graded k).FullSubcategory

/-- Uniform bound on the divided-power operators at any fixed node. -/
theorem dividedPowers_eventually_zero (X : t.GradedRep k) (i : Fin t.rank) :
    ∃ m : ℕ, ∀ n > m, ∀ s, X.obj.ρ (dp (t.quantumDatum k) s i n) = 0 := by
  obtain ⟨_,⟨p⟩⟩ := X.property
  exact p.integrable i

/-- The Cartan matrix row, in Mathlib's convention, is the displacement
of the positive simple root vector in Dynkin coordinates. -/
theorem displacement_pos (i j : Fin t.rank) (n : ℕ) :
    displacement (t.quantumDatum k) .pos i n j = n * t.cartan i j := rfl

theorem displacement_neg (i j : Fin t.rank) (n : ℕ) :
    displacement (t.quantumDatum k) .neg i n j = n * (-t.cartan i j) := rfl

end CatLib.WZW.DynkinType
