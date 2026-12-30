/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:30:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RigidFiber

/-! # Detecting rigidity from an asymptotic trace formula

Only geometrically irreducible pure systems need to be tested. The
point sums can have arbitrary errors of strictly smaller order. For
the second term it suffices to detect whether its multiplicity is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Filter Topology groupCohomology

variable {G B H V K : Type} [Group G] [Group B] [Group H] [TopologicalSpace H]
  [TopologicalSpace B] [NormedField K] [AddCommGroup V] [Module ℂ V]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl p}
  {ι : ℂ ≃+* PadicAlgCl ℓ} {X : FrobeniusPoints H} {e : B →* H}

theorem continuousRigid_iff (φ : ℂ →+* K) (α : Representation ℂ B V) :
    ContinuousRigid φ α ↔ adicH1 φ α = ⊥ := by
  constructor
  · intro h
    apply bot_unique
    rintro _ ⟨b,cb,rfl⟩
    obtain ⟨w,hw⟩ := h b cb
    exact (H1π_eq_zero_iff b).mpr ⟨w,funext hw⟩
  intro h b cb
  have z : H1π (Rep.of α) b ∈ adicH1 φ α := ⟨b,cb,rfl⟩
  rw [h,Submodule.mem_bot] at z
  obtain ⟨w,hw⟩ := (H1π_eq_zero_iff b).mp z
  exact ⟨w,congrFun hw⟩

variable [FiniteDimensional ℂ V]

theorem finite_adicH1 [Group.FG G] {s : G →* B}
    (d : DenseRange s) {φ : ℂ →+* K} {α : Representation ℂ B V}
    (c : PlaceContinuous φ α) : FiniteDimensional ℂ (adicH1 φ α) := by
  have := finite_h1 (Rep.of (pull α s))
  exact Module.Finite.of_injective _ (adicRestriction_injective c d)

namespace FrobeniusPoints

variable (X V) in
/-- The leading multiplicity need not be specified. The second one
vanishes exactly for rigid systems. A finite expansion modulo an
error of smaller order suffices. -/
def RigidityWeights (e : B →* H) (κ : ℂ ≃+* PadicAlgCl p) : Prop :=
  ∀ π : Representation ℂ H V, PureSimple e X.forward κ π →
    ∃ a b : ℕ, ∃ P : WeightExpansion X.high X.middle a b,
      (b = 0 ↔ RigidOn e κ π) ∧
      Tendsto (fun m : ℕ => (P.moment m -
        ((X.points m).map (fun x => character π x * character π x⁻¹)).sum) /
          (X.middle : ℂ) ^ m) atTop (𝓝 0)

theorem RigidityWeights.carries (a : X.RigidityWeights V e κ)
    (b : X.RigidityWeights V e ι) : CarriesRigidity V e X.forward κ ι := by
  intro π τ h t poly r
  obtain ⟨_,m,P,z,u⟩ := a π h
  obtain ⟨_,n,Q,w,v⟩ := b τ t
  have eq : m = n := by
    refine (P.dimensions_of_limit Q X.pos X.gap ?_).2
    have lim := u.sub v
    rw [sub_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have e' : ((X.points k).map (fun x => character π x * character π x⁻¹)).sum =
        ((X.points k).map (fun x => character τ x * character τ x⁻¹)).sum := by
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro x hx
      have h := poly x (X.mem k hk x hx)
      rw [character_of_charpoly h,character_of_charpoly (inverse_of_charpoly h)]
    rw [e',← sub_div,sub_sub_sub_cancel_right]
  exact w.mp (eq ▸ z.mpr r)

theorem Weights.rigidity [ContinuousInv B] [Group.FG G] {s : G →* B}
    (a : X.Weights V e κ) (d : DenseRange s) (ce : Continuous e) :
    X.RigidityWeights V e κ := by
  intro π h
  have ss : π.IsSemisimpleRepresentation := by
    have ir := irreducible_of_pull e h.irr
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ H) π.asModule := inferInstance
    infer_instance
  obtain ⟨P,u⟩ := a π h.cont ss h.det h.pure
  refine ⟨_,_,P,?_,?_⟩
  · have c : PlaceContinuous κ.toRingHom (pull π e) := h.cont.comp ce
    have := finite_adicH1 d c.linHom
    rw [RigidOn,continuousRigid_iff]
    exact Submodule.finrank_eq_zero
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [u m hm,sub_self,zero_div]

end FrobeniusPoints
end CatLib.Frobenius.External.Companion
