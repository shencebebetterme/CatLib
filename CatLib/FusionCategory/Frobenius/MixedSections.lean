/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:06:21 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.UniformInterpolation
public import CatLib.FusionCategory.Frobenius.UniformDiagonal

/-! # One section on recurrent, virtually abelian and mixed systems

The same four-point functional serves every marked diagonal in the paper
and every interpolation in every length and rank at this twist level.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open External.Companion External.Companion.Weights Association Sphere
open scoped TensorProduct
variable {ℓ r n k m : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V W G : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : GroupOf r n →ₜ* GroupOf r n} {R : Representation ℂ (GroupOf r n) V}
    {T : Representation ℂ (GroupOf r n) W}
    {A : Representation ℂ (Ordered r n) V} {B : Representation ℂ (Ordered r n) W}


open groupCohomology Hodge Hodge.Weighted External
variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {η : Representation ℂ G U}
  {μ : Hodge.Weighted.Weights (Ordered r 4)}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {p : ℕ} {D : Pencil.Chart Growth.first (GroupOf r n)} {f : FreePair}


variable {Q : Packets n} {δ : GroupOf r 4 →ₜ* GroupOf r 4}

def AllSystems (μ : Hodge.Weighted.Weights (Ordered r 4)) : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ (Ordered r n) V), Interpolable τ → Chambers μ τ

theorem AllSystems.system (h : AllSystems μ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Hodge.Weighted.System μ V := by
  let R := Representation.trivial ℂ (Ordered r 5) V
  have m : (range R).Finite := by
    apply (Set.finite_singleton (1 : End ℂ V)).subset
    rintro _ ⟨g,rfl⟩
    exact Set.mem_singleton_iff.mpr rfl
  exact (h _ (by decide) V R (finite_interpolable m)).system

theorem AllSystems.summand (h : AllSystems μ) (hn : 0 < n)
    (s : Summand A B) (t : Interpolable B) : Chambers μ A :=
  s.chambers (h.system V) (h n hn W B t)

theorem AllSystems.mixed (a : AllSystems μ) (hr : 0 < r) (hn : 0 < n)
    (s : A.IsSemisimpleRepresentation) (l : RecurrentPlaces A)
    (t : B.IsSemisimpleRepresentation) (h : VirtuallyAbelian B) :
    Chambers μ (A.tprod B) :=
  a _ hn _ _ (Torus.mixed hr s l t h)

theorem AllSystems.pentagon (a : AllSystems μ) (w : UniformOrdered r) (hr : 0 < r)
    {τ : Representation ℂ (Ordered r 5) V} (h : Interpolable τ) :
    ∃ s : EdgeSemisimple τ Five.chart, SimpleTests (a.system V).forms τ Five.chart s :=
  (compatible_iff_simple _ _ _ hr (h.semi (w.at_length (by decide)))).mp
    ((a 5 (by decide) _ τ h).solve Five.chart)

theorem mixed_sections (w : ∀ r, 0 < r → UniformOrdered r) :
    ∃ μ : SectionFamily, (∀ r, 0 < r → AllSystems (μ r)) ∧ DiagonalChambers μ := by
  have a (r) : ∃ μ, 0 < r → AllSystems (r := r) μ := by
    by_cases hr : 0 < r
    · obtain ⟨μ,t⟩ := uniform (w r hr) hr
      exact ⟨μ,fun _ => t⟩
    exact ⟨0,fun h => (hr h).elim⟩
  choose μ t using a
  have b : AllRecurrent μ := fun r n hr hn V _ _ _ τ s h => t r hr n hn V τ (recurrent s h)
  exact ⟨μ,t,b.diagonal fun r _ hr hn => (w r hr).at_length hn⟩

end CatLib.Frobenius.Growth.Torus
