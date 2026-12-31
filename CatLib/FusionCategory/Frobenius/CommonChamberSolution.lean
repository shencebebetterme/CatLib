/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:04:52 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.ChamberSpecialization

/-! # Pulling a common chamber solution back to the original systems

All systems use the same iterate of the same substitution. A final
normalization extends the prescribed endpoint data to all four-point tests.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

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

theorem Single.local_solution (h : Single μ Q A) (κ : ℂ ≃+* PadicAlgCl ℓ) :
    Move.LocalSolution κ μ Q A := by
  obtain ⟨a,b⟩ := (compatible_corners h.system).mp h.solve
  exact ⟨a,Move.basic_of_system κ h.system,b⟩

theorem pulled_solution (hr : 0 < r) (a : Move.Aligned f δ) (t : Testing κ p r n D f σ)
    (c : PlaceContinuous κ.toRingHom R) {j : ℕ} (h : Single μ Q (translate σ R j))
    {ν : Hodge.Weighted.Weights (Ordered r 4)} (l : Hodge.Weighted.System ν V) :
    Single (Correction.adjust ((Move.push κ δ)^[j] μ) ν) Q (discrete R) := by
  have y := (h.local_solution κ).iterate hr a t c
  exact Single.correct hr l y.edge
    (of_basic y.basic y.edge (c.bounded.comp (External.Companion.incl _)) y.solve)

section
open External.Companion External.Companion.Weights Association Sphere Hodge External
variable {ℓ r : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ι : Type} [Fintype ι] {n : ι → ℕ} {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    {A : ∀ i, Representation ℂ (Ordered r (n i)) (V i)}

    {Y : ∀ i, Point κ → Representation ℂ (Ordered r (n i)) (V i)}
    {Q : ∀ i, Packets (n i)}

open Hodge.Weighted


theorem common_at_place (w : UniformOrdered r) (hr : 0 < r) (hn : ∀ i, 0 < n i)
    (h : ∀ i, InterpolableAt κ (A i)) (Q : ∀ i, Packets (n i)) :
    ∃ μ, ∀ i, Single μ (Q i) (A i) := by
  obtain ⟨f,δ,p,k,a,s⟩ := common_action w hn h
  choose D σ R t c e v using s
  let I i := Classical.choice (v i)
  obtain ⟨j,μ,l⟩ := common_sample (Y := fun i => (I i).action) w hr Q hn
    (fun i => (I i).varies) (fun i => (I i).roots)
  obtain ⟨ν,b⟩ := Growth.Coordinates.all_ranks hr κ id
  refine ⟨Correction.adjust ((Move.push κ δ)^[k*j] μ) ν,fun i => ?_⟩
  rw [← e i]
  exact pulled_solution hr a (t i) (c i)
    ((l i).project ((I i).time j) (l i).system) (b.system hr _)

theorem common_finite (w : UniformOrdered r) (hr : 0 < r) (hn : ∀ i, 0 < n i)
    (h : ∀ i, Interpolable (A i)) (Q : ∀ i, Packets (n i)) :
    ∃ μ, ∀ i, Single μ (Q i) (A i) := by
  obtain ⟨ℓ,e,κ,y⟩ := common_place h
  exact common_at_place w hr hn y Q

end

end CatLib.Frobenius.Growth.Torus
