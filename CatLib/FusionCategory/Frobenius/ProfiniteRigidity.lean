/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:36:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicCocycles
public import CatLib.FusionCategory.Frobenius.PowerCompletion
public import CatLib.FusionCategory.Frobenius.AffineTriangle

/-! # Continuous rigidity and discrete parabolic rigidity

For a profinite group obtained by completing a quotient by the local
power relations, vanishing of continuous H¹ is equivalent to the local
coboundary criterion on the discrete group. This comparison is natural
for continuous automorphisms of the profinite group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open groupCohomology TwistQuotient

variable {G P W : Type} [Group G] [Group P] [TopologicalSpace P]
  [AddCommGroup W] [Module ℂ W] {L : Type} [NormedField L]
  {κ : ℂ →+* L} {S : Set G} {r : ℕ} {α : Representation ℂ P W}

/-- Vanishing of continuous H¹ at the chosen place. -/
def ContinuousRigid (κ : ℂ →+* L) (α : Representation ℂ P W) : Prop :=
  ∀ B : cocycles₁ (Rep.of α), PlaceContinuous κ (fun a => (B a : W)) →
    ∃ w : W, ∀ a, α a w - w = B a

theorem continuousRigid_of_parabolic {s : G →* P}
    (dense : DenseRange s) (hr : 0 < r) (pow : ∀ g ∈ S, s (g^r) = 1)
    (c : PlaceContinuous κ α) (h : Parabolic S (Rep.of (pull α s))) :
    ContinuousRigid κ α := by
  intro B hB
  let b : cocycles₁ (Rep.of (pull α s)) := ⟨fun g => B (s g),
    (mem_cocycles₁_iff _).mpr fun g k => by
      rw [map_mul]
      exact (mem_cocycles₁_iff B).mp B.2 _ _⟩
  have local' (g : G) (hg : g ∈ S) : ∃ w : W, b g = α (s g) w - w := by
    apply AffineTriangle.exact_at _ hr b g
    change B (s (g^r)) = 0
    rw [pow g hg,cocycles₁_map_one]
  obtain ⟨w,hw⟩ := (H1π_eq_zero_iff b).mp (h b local')
  exact ⟨w,((c.map (LinearMap.applyₗ w)).sub (.const w)).dense_ext hB dense
    (fun g => congrFun hw g)⟩

theorem ContinuousRigid.precomp (h : ContinuousRigid κ α) (φ : P ≃ₜ* P) :
    ContinuousRigid κ (pull α φ.toMulEquiv.toMonoidHom) := by
  intro B hB
  let b : cocycles₁ (Rep.of α) := ⟨fun g => B (φ.symm g),
    (mem_cocycles₁_iff _).mpr fun g k => by
      rw [map_mul,(mem_cocycles₁_iff B).mp B.2]
      change α (φ (φ.symm g)) _ + _ = α g _ + _
      rw [φ.apply_symm_apply]⟩
  obtain ⟨w,hw⟩ := h b (hB.comp φ.symm.continuous)
  refine ⟨w,fun g => ?_⟩
  have eq : α (φ g) w - w = B (φ.symm (φ g)) := hw (φ g)
  rw [φ.symm_apply_apply] at eq
  exact eq

variable [Group.FG G] [FiniteDimensional ℂ W] {p : ℕ} [Fact p.Prime]
  {ι : ℂ ≃+* PadicAlgCl p} {τ : Representation ℂ (geometric S r) W}

theorem extend_parabolic (c : PlaceContinuous ι.toRingHom τ)
    (b : cocycles₁ (Rep.of (pull τ (project S r))))
    (hb : ∀ g ∈ S, ∃ w : W, b g = τ (project S r g) w - w) :
    ∃ B : cocycles₁ (Rep.of τ), PlaceContinuous ι.toRingHom (fun a => (B a : W)) ∧
      ∀ g, B (project S r g) = b g := by
  let E := Rep.of (pull τ (incl (powerGroup S r)))
  have triv (g : G) (hg : g ∈ S) : (inflate E).ρ (g^r) = 1 := by
    change τ (project S r (g^r)) = 1
    rw [project_power S r hg,map_one]
  obtain ⟨a,ha⟩ := descend E b (relations_le S (fun _ => r) b triv hb)
  obtain ⟨B,hB,e⟩ := extend_cocycle c a
  exact ⟨B,hB,fun g => (e _).trans (ha g)⟩

theorem parabolic_iff_continuous (hr : 0 < r) (c : PlaceContinuous ι.toRingHom τ) :
    Parabolic S (Rep.of (pull τ (project S r))) ↔ ContinuousRigid ι.toRingHom τ := by
  refine ⟨continuousRigid_of_parabolic (project_dense S r) hr
    (fun _ hg => project_power S r hg) c,?_⟩
  intro h b hb
  obtain ⟨B,hB,e⟩ := extend_parabolic c b hb
  obtain ⟨w,hw⟩ := h B hB
  exact (H1π_eq_zero_iff b).mpr ⟨w,funext fun g => (hw _).trans (e g)⟩

end CatLib.Frobenius.External.Companion
