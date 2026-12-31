/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:27:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NumberFieldVariations

/-! # A discreteness criterion for the full boundary test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000


namespace Association

open ArtinBraid Disk.Cuts Sphere Blocks External
variable {n r ℓ p i j : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

local notation "Γ" => GroupOf r n
local notation "ι" => External.Companion.incl (Ordered r n)

open AlgebraicPoints Filter Topology

def WeightedFaces (r n : ℕ) : Prop :=
  ∃ D : Pencil.Chart first (GroupOf r n),
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ), p.Prime → ℓ ≠ p →
    ∀ U : Set FreePair, IsOpen U → 1 ∈ U →
      ∃ f ∈ U, ∃ σ, Testing κ p r n D f σ ∧ NaturalReorders σ

variable [FiniteDimensional ℂ V]

/-- The action can be taken to fix an arbitrary discrete quotient of
the completed group. The whole orbit fails the same restriction test. -/
theorem WeightedFaces.orbit (w : WeightedFaces r n) (hr : 0 < r) (size : 5 ≤ n)
    (c : PlaceContinuous κ.toRingHom ρ)
    (s : (discrete ρ).IsSemisimpleRepresentation) (b : Undetected (discrete ρ))
    {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F] (z : Γ →ₜ* F) :
    ∃ (σ : Γ →ₜ* Γ) (g : Ordered r n), (∀ x, z (σ x) = z x) ∧
      (Set.range fun j => character (translate σ ρ j) g).Infinite ∧
      ∀ j, SameData (discrete ρ) (translate σ ρ j) ∧ Undetected (translate σ ρ j) := by
  obtain ⟨D,test⟩ := w
  obtain ⟨N,bound⟩ := eventually_atTop.mp (eventually_avoids c)
  obtain ⟨p,hp,d⟩ := Nat.exists_infinite_primes (max N (max ℓ (Nat.card (Equiv.Perm D.Sheets))+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (close_splits z)
  obtain ⟨f,v,σ,t,m⟩ := test ℓ κ p d (by omega) W op one
  obtain ⟨g,k⟩ := varying_trace t ⟨d,by omega⟩ (by omega) c (bound p (by omega) d) s
    (fun h => b.no_fan size (h.fan hr s))
  exact ⟨σ,g,t.fixes_quotient z (sub v),k,t.variations m size c s b⟩

theorem WeightedFaces.traces (w : WeightedFaces r n) (hr : 0 < r) (size : 5 ≤ n)
    (s : τ.IsSemisimpleRepresentation) (b : Undetected τ) :
    ∃ g : Ordered r n,
      {x : ℂ | ∃ π, SameData τ π ∧ Undetected π ∧ character π g = x}.Infinite := by
  have := ordered_fg r n
  obtain ⟨ℓ,u,κ,h⟩ := common_bounded (fun _ : Unit => τ)
  obtain ⟨ρ,c,e⟩ := extend_bounded κ τ (h ())
  rw [← e] at s b ⊢
  obtain ⟨σ,g,_,inf,k⟩ := w.orbit hr size c s b (1 : Γ →ₜ* Unit)
  exact ⟨g,inf.mono (by rintro _ ⟨i,rfl⟩; exact ⟨_,(k i).1,(k i).2,rfl⟩)⟩

theorem WeightedFaces.number_traces (w : WeightedFaces r n) (hr : 0 < r) (size : 5 ≤ n)
    (i : τ.IsIrreducible) (m : NumberAction τ) (b : Undetected τ) :
    ∃ g : Ordered r n,
      {x : ℂ | ∃ π, SameData τ π ∧ NumberFailure π ∧ character π g = x}.Infinite := by
  have s : τ.IsSemisimpleRepresentation := by
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ (Ordered r n)) τ.asModule := inferInstance
    infer_instance
  obtain ⟨g,h⟩ := w.traces hr size s b
  exact ⟨g,number_variations size i m h⟩

def FiniteFaceTraces (n r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (Ordered r n) V), τ.IsIrreducible → NumberAction τ →
    ∀ g : Ordered r n,
      {x : ℂ | ∃ π, SameData τ π ∧ NumberFailure π ∧ character π g = x}.Finite

/-- It suffices to bound the number of possible traces at each word
separately, even without any uniformity in the word or the dimension. -/
theorem WeightedFaces.finite_iff (w : WeightedFaces r n) (hr : 0 < r) (size : 5 ≤ n) :
    FullTest n r ↔ FiniteFaceTraces n r := by
  constructor
  · intro h W _ _ _ π _ _ g
    apply Set.finite_empty.subset
    rintro _ ⟨θ,_,⟨i,b,_,e,k⟩,_⟩
    exact (k (h W θ i b e)).elim
  rw [full_iff_numbers hr size]
  intro h W _ _ _ π i _ b m t
  by_contra bad
  obtain ⟨g,k⟩ := w.number_traces hr size i m.linear ⟨b,t,bad⟩
  exact k (h W π i m.linear g)

end Association

end CatLib.Frobenius.Growth
