/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:00:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalRestriction
public import CatLib.FusionCategory.Frobenius.ProjectiveModel

/-! # Integrality for cohomologically rigid local systems

Separate the arithmetic theorem [7, Thm. 1.1] from the geometric
comparison used in its application. The compactification is described
by its degree-one data and the images of punctured neighborhoods.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ColoredBraid Sphere groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {g : G}

def QuasiUnipotent (ρ : Representation ℂ G V) (g : G) : Prop :=
  ∃ m : ℕ, 0 < m ∧ IsNilpotent (ρ (g^m) - 1)

theorem Periodic.quasiUnipotent (e : Periodic ρ g) : QuasiUnipotent ρ g := by
  obtain ⟨m,hm,h⟩ := e
  exact ⟨m,hm,1,by rw [pow_one,h,sub_self]⟩

theorem Periodic.traceZero (e : Periodic ρ g) :
    Periodic (traceZero ρ).toRepresentation g := by
  obtain ⟨m,hm,h⟩ := e
  have hi : ρ (g^m)⁻¹ = 1 := by
    simpa only [map_mul,h,one_mul] using
      (congrArg ρ (mul_inv_cancel (g^m))).trans (map_one ρ)
  refine ⟨m,hm,LinearMap.ext fun x => Subtype.ext ?_⟩
  change ρ (g^m) * (x.val * ρ (g^m)⁻¹) = x.val
  rw [h,hi,mul_one,one_mul]

/-- Degree-one data of a good compactification. For finite local
monodromy, restriction embeds middle-extension cohomology into ordinary
cohomology with image in the local kernel. No vanishing is postulated. -/
structure Compactification (G : Type) [Group G] where
  neighborhoods : Set (Subgroup G)
  middle : ∀ A : Rep.{0} ℂ G, [FiniteDimensional ℂ A] → Submodule ℂ (H1 A)
  leray : ∀ (A : Rep.{0} ℂ G) [FiniteDimensional ℂ A],
    (∀ L ∈ neighborhoods, ∀ g ∈ L, Periodic A.ρ g) →
      middle A ≤ localKernel A neighborhoods

/-- [7, Thm. 1.1] in monodromy coordinates. We impose quasi-unipotence
on every local loop, in particular on the meridians. -/
def RigidIntegrality (X : Compactification G) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ L ∈ X.neighborhoods, ∀ g ∈ L, QuasiUnipotent ρ g) →
    X.middle (Rep.of (traceZero ρ).toRepresentation) = ⊥ → IntegralModel ρ

/-- Specialization to the configuration of points in the plane, unordered
within colors. Includes the peripheral and degree-one comparisons. -/
def EsnaultGroechenig : Prop :=
  ∀ {I : Type 1} {n : ℕ} (w : Fin n → I),
    ∃ X : Compactification (stabilizer w), Peripheral w X.neighborhoods ∧ RigidIntegrality X

theorem configuration (eg : EsnaultGroechenig) : ConfigurationIntegrality := by
  intro I n w V _ _ _ σ irr det order par
  obtain ⟨X,per,integral⟩ := eg w
  have finite := per.finiteOrder (σ := σ) order
  apply IntegralModel.stableSpan
  refine integral σ irr det (fun L hL b hb => (finite L hL b hb).quasiUnipotent) ?_
  apply bot_unique
  exact (X.leray _ fun L hL b hb => (finite L hL b hb).traceZero).trans
    (per.rigid_traceZero par).le

end CatLib.Frobenius.External
