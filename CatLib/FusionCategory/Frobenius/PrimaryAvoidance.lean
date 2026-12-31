/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:40:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeToQuotient
public import CatLib.FusionCategory.Frobenius.SpecializationMap

/-! # Recognition of the residual prime condition by primary elements -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Topology Filter Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

/-- Test the compact quotient by the kernel using all the linear coordinates.
This implication works uniformly for systems obtained after choosing the prime. -/
theorem avoids_of_primary (hp : p.Prime) (c : PlaceContinuous κ.toRingHom ρ)
    (h : ∀ g, Primary p g → ρ g = 1) : Avoids κ p ρ := by
  let t := QuotientGroup.mk' ρ.ker
  have ct : Continuous t := QuotientGroup.continuous_mk
  have cl : IsClosed (ρ.ker : Set G) := c.closed_equal (.const 1)
  have := quotient_disconnected ρ.ker cl
  intro g a
  have ph : Primary p (t g) := by
    apply (primary_iff _).mpr
    intro N
    let s : Set G := (t ⁻¹' (N : Set (G ⧸ ρ.ker)))ᶜ
    have k : IsCompact s := (N.isOpen.preimage ct).isClosed_compl.isCompact
    let m (x : G) (f : Dual ℂ (End ℂ V)) := κ (f (ρ x))
    have cm : Continuous m := continuous_pi fun f => c f
    have cv : Tendsto (fun n : ℕ => m (g^(p^n))) atTop (𝓝 (m 1)) := by
      apply tendsto_pi_nhds.mpr
      intro f
      unfold m
      rw [map_one]
      exact a f
    by_contra! bad
    obtain ⟨y,hy,e⟩ := (k.image cm).isClosed.mem_of_tendsto cv
      (Eventually.of_forall fun n => mem_image_of_mem m
        (show g^(p^n) ∈ s by change t (g^(p^n)) ∉ N; rw [map_pow]; exact bad n))
    have b : ρ y = 1 := by
      by_contra ne
      obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr ne)
      have eq : f (ρ y) = f (ρ 1) := κ.injective (congrFun e f)
      rw [map_sub,eq,map_one,sub_self] at hf
      exact zero_ne_one hf
    have z : t y = 1 := (QuotientGroup.eq_one_iff _).mpr b
    exact hy (show t y ∈ N by rw [z]; exact N.one_mem)
  obtain ⟨x,hx,e⟩ := ph.lift hp ct
  let L := QuotientGroup.lift ρ.ker ρ le_rfl
  exact (congrArg L e.symm).trans (h x hx)

end CatLib.Frobenius.External.Companion
