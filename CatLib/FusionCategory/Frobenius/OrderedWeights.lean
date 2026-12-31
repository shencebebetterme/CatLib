/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:32:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedIntervals
public import CatLib.FusionCategory.Frobenius.SplittingByPencils

/-! # Simultaneous weight and splitting tests for ordered configurations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set Disk.Intervals
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
variable {n a b c d e i j : ℕ}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {f : FreePair} {x y : G}

open Pencil Module
variable {r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

abbrev GroupOf (r n : ℕ) := completion (Sphere.Ordered r n)

theorem on_intervals (S : Subgroup (GroupOf r n)) (c : IsClosed (S : Set (GroupOf r n)))
    (a : ∀ i j, i ≤ j → j ≤ n → (ordered r n).t i j ∈ S) (g : GroupOf r n) : g ∈ S := by
  refine (incl_dense _).induction_on g c ?_
  intro x
  have eq := meridians (S.comap (incl _)) fun i j ij jn => by
    rw [Subgroup.mem_comap,← ordered_t]
    exact a i j ij jn
  exact (show x ∈ S.comap (incl _) from by rw [eq]; trivial)

theorem ordered_periodic {A : Type} [Ring A] (hr : 0 < r) (ρ : GroupOf r n →* A) :
    Pencil.Periodic ρ := by
  refine ⟨r,hr,fun S c h => on_intervals S c fun i j _ _ => h _ ?_⟩
  rw [← map_pow,ordered_period,map_one]

/-- One operator on the group together with the two marked tests and
the test on every iterate on a single cover of the line. -/
structure Testing (κ : ℂ ≃+* PadicAlgCl ℓ) (p r n : ℕ)
    (D : Chart first (GroupOf r n)) (f : FreePair) (σ : GroupOf r n →ₜ* GroupOf r n) : Prop where
  coherent : Coherent (ordered r n) f
  flip : evaluate second first f = f⁻¹
  weighted : WeightedWord κ p r f
  onto : Surjective σ
  moves : Act (ordered r n) f σ
  test : ∃ α : FreePair →* FreePair, Surjective α ∧ D.Compatible α σ.toMonoidHom ∧
    ∀ k : ℕ, 0 < k → Chart.Test κ p first (Pencil.power α k)

def WeightedOrdered (r n : ℕ) : Prop :=
  ∃ D : Chart first (GroupOf r n),
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ), p.Prime → ℓ ≠ p →
    ∀ U : Set FreePair, IsOpen U → 1 ∈ U →
      ∃ f ∈ U, ∃ σ, Testing κ p r n D f σ

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (GroupOf r n) V} {D : Chart first (GroupOf r n)}
  {σ : GroupOf r n →ₜ* GroupOf r n}

theorem Testing.splitting (t : Testing κ p r n D f σ) (hr : 0 < r)
    (c : PlaceContinuous κ.toRingHom ρ) (h : Suitable κ p D ρ)
    {u : End ℂ (imageAlgebra ρ)} (b : Pencil.Transport ρ σ.toMonoidHom u) :
    ρ.IsSemisimpleRepresentation := by
  obtain ⟨_,s,w,j⟩ := t.test
  exact b.splitting c (ordered_periodic hr ρ) h w s j

end Association

end CatLib.Frobenius.Growth
