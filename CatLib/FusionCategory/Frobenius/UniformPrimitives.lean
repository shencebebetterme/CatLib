/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:19:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PaddedPrimitives
public import CatLib.FusionCategory.Frobenius.DependentWeights
public import CatLib.FusionCategory.Frobenius.RotationPeriods

/-! # One spectral choice for all four-point systems of all ranks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Coordinates
open Sphere Hodge.Weighted groupCohomology
variable {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {α : FreePair → FreePair}
    {μ : Hodge.Weighted.Weights (Ordered r 4)}

structure Trial (r : ℕ) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  t : Test r V

attribute [instance] Trial.add Trial.mod Trial.finite

def Uniform (κ : ℂ ≃+* PadicAlgCl ℓ) (α : FreePair → FreePair)
    (μ : Hodge.Weighted.Weights (Ordered r 4)) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (t : Test r V), t.Accepts κ α (lift μ t.b.val)

/-- Put a finite collection on a single space by adjoining trivial
summands. Then use linear compactness for the family of all ranks. -/
theorem all_ranks (hr : 0 < r) (κ : ℂ ≃+* PadicAlgCl ℓ) (α : FreePair → FreePair) :
    ∃ μ : Hodge.Weighted.Weights (Ordered r 4), Uniform κ α μ := by
  have individual (i : Trial r) : ∃ v, i.t.Accepts κ α v := by
    obtain ⟨_,h⟩ := Test.choose_all r κ i.V α hr
    exact ⟨_,h i.t⟩
  choose v h using individual
  let U (i : Trial r) : Submodule ℂ i.V :=
    LinearMap.ker (i.t.rep (Four.zero r) - 1) ⊓
      ((Hodge.Weighted.support (shift i.t.b (v i))).toSubmodule ⊓
        if i.t.Prescribed κ α then ⊥ else ⊤)
  have fin (s : Finset (Trial r)) :
      ∃ μ : Hodge.Weighted.Weights (Ordered r 4), ∀ i ∈ s, lift μ i.t.b.val - v i ∈ U i := by
    let d := s.sup (fun i => finrank ℂ i.V)
    obtain ⟨μ,u⟩ := Test.choose_all r κ (Fin d → ℂ) α hr
    refine ⟨μ,fun i hi => (Test.accepts_iff (h i)).mp ?_⟩
    have le : finrank ℂ i.V ≤ d := Finset.le_sup (f := fun j : Trial r => finrank ℂ j.V) hi
    obtain ⟨T,p⟩ := i.t.of_rank κ α le
    exact p μ (u T)
  obtain ⟨μ,k⟩ := simultaneous_dependent Trial.V (fun i : Trial r => i.t.b.val) v U fin
  refine ⟨μ,fun V _ _ _ t => ?_⟩
  let i : Trial r := { V := V, t := t }
  exact (Test.accepts_iff (h i)).mpr (k i)

theorem Uniform.system (hr : 0 < r) (m : Uniform κ α μ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Hodge.Weighted.System μ V :=
  ⟨fun σ s b => (m V ⟨σ,s,b⟩).start, fun _ => normalizes hr (m V)⟩

def Uniform.choice {f : FreePair} (hr : 0 < r) (m : Uniform κ (Primitive.forward f) μ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Primitive.Choice κ f V r :=
  ⟨μ,m.system hr V,fun t => (m V t).extra⟩

end Coordinates

end CatLib.Frobenius.Growth
