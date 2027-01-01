/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:12:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedMatching
public import CatLib.FusionCategory.Frobenius.IntegralCharacter
public import CatLib.FusionCategory.Frobenius.CyclicPeripheral

/-! # Quasi-unipotent integrality from marked comparisons

Use exactly the local kernel of the cyclic disk twists as the degree-one
comparison. The proof gives integral models for every parabolically
rigid system with quasi-unipotent twists and finite determinant.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open ColoredBraid Sphere Constituent Deformation
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {S : Set G} {r : ℕ} {π : Representation ℂ G V}

attribute [local instance] TraceField.nf

theorem MarkedInput.integral [Group.FG G] (h : MarkedInput V S r) (hr : 0 < r)
    (fin : (quasiFamily V S r).Finite) (a : QuasiAdmissible S r π) :
    IntegralModel π := by
  apply (integralModel_iff_character π a.irr).mpr
  obtain ⟨F⟩ := marked_trace_field hr a
  intro g
  apply F.integral_of_bounded g
  intro v _
  obtain ⟨ℓ,hℓ,m⟩ := rational_prime v
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨ι,t,_⟩ := above_prime F v m
  exact boundedAt_of_norm F t (h.bound hr fin ι ⟨π,a,rfl⟩) g

variable {I : Type 1} {n : ℕ}

theorem marked_configuration (w : Fin n → I)
    (h : ∀ r, 0 < r → MarkedInput V (twists (stabilizer w)) r)
    (σ : Representation ℂ (stabilizer w) V) (irr : σ.IsIrreducible)
    (det : determinantFinite σ) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent σ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (σ.linHom σ))) :
    IntegralModel σ := by
  have := stabilizer_fg w
  obtain ⟨r,hr,pow⟩ := uniform_quasi_period w σ q
  exact (h r hr).integral hr (quasiFamily_finite V w hr) ⟨irr,det,pow,rig⟩

theorem esnaultGroechenig_of_marked
    (h : ∀ {I : Type 1} {n : ℕ}, 3 ≤ n → ∀ w : Fin n → I,
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (r : ℕ), 0 < r → MarkedInput V (twists (stabilizer w)) r) :
    EsnaultGroechenig := by
  intro I n w
  rcases le_or_gt 3 n with hn|hn
  · refine ⟨twistData w,cyclicTwists_peripheral w,?_⟩
    intro V _ _ _ σ irr det q z
    exact marked_configuration w (h hn w V) σ irr det
      (fun g m => q _ ⟨g,m,rfl⟩ g (Subgroup.mem_zpowers g))
      ((parabolic_iff_traceZero σ).mpr ((twistData_iff w _).mp z))
  exact esnaultGroechenig_small w (by omega)

end CatLib.Frobenius.External.Companion
