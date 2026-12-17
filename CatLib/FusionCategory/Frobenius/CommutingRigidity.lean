/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:19:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommutingEnd

/-! # Descent of parabolic rigidity to a summand of a commuting section -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.StrandDescent.Summand
open Module RankOneUpdate Constituent Sphere groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {p : G →* H} {s : H →* G}
    {τ : Representation ℂ H W}
    (d : Summand ρ s τ) (c : Commuting ρ p s)
    (irr : ρ.IsIrreducible) [FiniteDimensional ℂ W] [Nontrivial W] (simple : τ.IsIrreducible)

include d c irr simple

theorem intertwiner :
    ∃ L : End ℂ W →ₗ[ℂ] End ℂ V, (∀ X v, d.P (L X (d.i v)) = X v) ∧
      ∀ g X, L (τ.linHom τ (p g) X) = ρ.linHom ρ g (L X) := by
  choose F hf using d.extend c irr simple
  let L : End ℂ W →ₗ[ℂ] End ℂ V := {
    toFun := F
    map_add' := by
      intro X Y
      apply LinearMap.ext
      intro v
      apply d.separate c irr
      intro k hk
      simp only [LinearMap.add_apply,map_add,hf _ k hk]
    map_smul' := by
      intro a X
      apply LinearMap.ext
      intro v
      apply d.separate c irr
      intro k hk
      simp only [LinearMap.smul_apply,RingHom.id_apply,map_smul,hf _ k hk] }
  refine ⟨L,fun X v => ?_,fun g X => ?_⟩
  · simpa only [L,LinearMap.coe_mk, AddHom.coe_mk,map_one,End.one_apply,d.left] using hf X 1 (map_one _) (d.i v)
  apply LinearMap.ext
  intro v
  apply d.separate c irr
  intro k hk
  change d.P (ρ k (F _ v)) = d.P (ρ k (ρ g (F X (ρ g⁻¹ v))))
  have he : p (k*(g*(s (p g))⁻¹)) = 1 := by simp [hk,c.retract]
  rw [hf _ k hk,d.transport c g k hk,hf X _ he]
  have e := d.transport c g k hk (ρ g⁻¹ v)
  rw [← End.mul_apply (ρ g),← map_mul,mul_inv_cancel,map_one,End.one_apply] at e
  change τ (p g) (X (τ (p g)⁻¹ (d.P (ρ k v)))) = _
  rw [e,← End.mul_apply (τ (p g)⁻¹),← map_mul,inv_mul_cancel,map_one,End.one_apply]

theorem rigid {A : Set G} {B : Set H} (send : ∀ g ∈ A, p g ∈ B)
    (rig : Parabolic A (Rep.of (ρ.linHom ρ))) :
    Parabolic B (Rep.of (τ.linHom τ)) := by
  obtain ⟨L,back,eq⟩ := d.intertwiner c irr simple
  intro b hb
  let z : cocycles₁ (Rep.of (ρ.linHom ρ)) :=
    ⟨fun g => L (b (p g)),(mem_cocycles₁_iff _).mpr fun g h => by
      change L (b (p (g*h))) = ρ.linHom ρ g (L (b (p h))) + L (b (p g))
      rw [map_mul,(mem_cocycles₁_iff b).mp b.2,map_add,← eq]⟩
  have zero : H1π _ z = 0 := by
    apply rig z
    intro g hg
    obtain ⟨X,hX⟩ := hb _ (send _ hg)
    refine ⟨L X,?_⟩
    change L (b (p g)) = ρ.linHom ρ g (L X) - L X
    rw [hX,← eq,map_sub]
  obtain ⟨Y,hY⟩ := (H1π_eq_zero_iff z).mp zero
  refine (H1π_eq_zero_iff b).mpr ⟨d.P.comp (Y.comp d.i),?_⟩
  funext y
  have t : ρ.linHom ρ (s y) Y - Y = L (b (p (s y))) := congrFun hY (s y)
  rw [c.retract] at t
  apply LinearMap.ext
  intro v
  have e := congrArg (fun X : End ℂ V => d.P (X (d.i v))) t
  rw [back] at e
  change τ y (d.P (Y (d.i (τ y⁻¹ v)))) - d.P (Y (d.i v)) = b y v
  rw [d.inc,map_inv s,← d.proj,← map_sub]
  exact e

end CatLib.Frobenius.External.StrandDescent.Summand
