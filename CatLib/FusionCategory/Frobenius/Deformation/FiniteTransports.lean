/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:54:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.FiniteProjectiveValues

/-! # Finite image from uniformly many Frobenius values in each sample
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Module Topology IsLocalRing
variable {G X K V R D : Type} [Group G] [Group X] [Field K] [AddCommGroup V] [Module K V]
    {ρ : Representation K G V} {j : G →* X}
    [TopologicalSpace X] [IsTopologicalGroup X] [TopologicalSpace G] [IsAlgClosed K]
    [FiniteDimensional K V] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Fintype D] [DecidableEq D]
    {L : MRep G D R} {ι : R →+* K}

theorem finite_of_transports (e : IsClosedEmbedding j) (n : j.range.Normal)
    (t : Adic L) (c : Coefficients (scalar ι L) ρ)
    (s : ρ.IsIrreducible) (u : 0 < finrank K V) (b : (range (LinearMap.det.comp ρ)).Finite)
    {P : ℕ → Set K} (w : UniformValues P)
    (h : ∀ (d : ℕ) (g : Fin d → G) (U : Set (Fin d → X)), U ∈ 𝓝 (j ∘ g) →
      ∃ m, ∃ y ∈ U, ∀ i, ∃ T, Transports j ρ (y i)⁻¹ T ∧ projectiveTrace T ∈ P m) :
    (range ρ).Finite := by
  choose a q using fun (x : X) (y : G) =>
    show ∃ z, j z = x * j y * x⁻¹ from n.conj_mem _ (show j y ∈ j.range from ⟨y,rfl⟩) x
  have d (y : G) : Continuous (fun x => a x y) := by
    apply e.isInducing.continuous_iff.mpr
    rw [show j ∘ (fun x => a x y) = fun x => x * j y * x⁻¹ from funext fun x => q x y]
    exact (continuous_id.mul continuous_const).mul continuous_inv
  have r {x : X} {T} (v : Transports j ρ x T) : ActsAt a ρ x T := fun y => v _ _ (q x y)
  let := ι.toAlgebra
  obtain ⟨f,l,z⟩ := c.projective_trace t s d
  have fin : (range ((f ∘ Inv.inv) ∘ j)).Finite := by
    apply (l.comp continuous_inv).finite_samples w
    intro d g U hU
    obtain ⟨m,y,mU,v⟩ := h d g U hU
    refine ⟨m,y,mU,fun i => ?_⟩
    obtain ⟨T,v,a⟩ := v i
    exact (z _ _ (r v)).symm ▸ a
  apply finite_of_projective s u b
  apply fin.subset
  rintro _ ⟨g,rfl⟩
  refine ⟨g⁻¹,?_⟩
  simp only [comp_apply,map_inv,inv_inv]
  exact z _ _ (r (Transports.geometric e.injective ρ g))

end CatLib.Frobenius.Deformation
