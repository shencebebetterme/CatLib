/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:46:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkingAverage

/-! # Comparing two algebraic pullbacks through a framed curve

The arrows are from the framed curve to the ambient stack and to the
curve with frames forgotten. We never require an algebraic section of
the gerbe of tangent roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open groupCohomology Boundary Sphere Representation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {r : ℕ} (A : Rep.{0} ℂ G)

variable {F H U V : Type} [Group F] [Fintype F] [Group H]
variable {A}


/-- Data of the two pullbacks in path coordinates. For a map of
coefficient systems we use naturality on the framed curve itself. -/
structure Pullbacks (ω : Integral A V) (e : U → V) (ι : F × H →* G)
    {B : Rep.{0} ℂ H} (η : Integral B U) where
  source : Integral (pull A ι) U
  target : Integral (pull B (MonoidHom.snd F H)) U
  attach : Preserves ω source e ι LinearMap.id
  forget : Preserves η target id (MonoidHom.snd F H) LinearMap.id
  flat : ∀ (L : A →ₗ[ℂ] B), (∀ t x, L (A.ρ (ι t) x) = B.ρ t.2 (L x)) →
    Preserves source target id (MonoidHom.id _) L
  stationary : ∀ i k b, source.path i i (k,1) b = 0

variable {ω : Integral A V} {e : U → V} {ι : F × H →* G}
    {B : Rep.{0} ℂ H} {η : Integral B U}

theorem Pullbacks.fixes (h : Pullbacks ω e ι η) (b : cocycles₁ A) (i j : U) :
    average A ι (h.source.segment i j (restrict b ι)) = h.source.segment i j (restrict b ι) := by
  apply average_fixes
  intro k
  have eq := h.source.loop_relation i j (k,1) (restrict b ι)
  rw [h.stationary,h.stationary,add_zero,zero_add] at eq
  exact eq

theorem Integral.pull_segment {φ : H →* G} {ψ : Integral (pull A φ) U}
    (h : Preserves ω ψ e φ LinearMap.id) (b : cocycles₁ A) (i j : U) :
    ω.segment (e i) (e j) b = ψ.segment i j (restrict b φ) := by
  have hh := h b (restrict b φ) ⟨0,fun g => by
    change b (φ g) - b (φ g) = _
    rw [sub_self,map_zero,sub_self]⟩ i j 1
  rw [map_one] at hh
  exact hh

theorem Pullbacks.compare (h : Pullbacks ω e ι η) (b : cocycles₁ A) (c : cocycles₁ B)
    (L : A →ₗ[ℂ] B) (lin : ∀ g x, L (A.ρ (ι (1,g)) x) = B.ρ g (L x))
    (z : B) (aff : ∀ g, L (b (ι (1,g))) - c g = B.ρ g z - z) (i j : U) :
    L (ω.segment (e i) (e j) b) = η.segment i j c := by
  let f := L.comp (average A ι)
  have hf : ∀ t x, f (A.ρ (ι t) x) = B.ρ t.2 (f x) := by
    intro t x
    rw [LinearMap.comp_apply,average_flat,lin,LinearMap.comp_apply]
  have ha (t : F × H) : f (b (ι t)) - c t.2 =
      B.ρ t.2 (L (center A ι b) + z) - (L (center A ι b) + z) := by
    have a := congrArg L (average_affine A ι b t)
    rw [map_sub,map_sub,lin] at a
    rw [LinearMap.comp_apply,← sub_add_sub_cancel _ (L (b (ι (1,t.2)))) _,a,aff,
      map_add,add_sub_add_comm]
  have eq := h.flat f hf (restrict b ι) (restrict c (MonoidHom.snd F H))
    ⟨_,ha⟩ i j 1
  change L (average A ι (h.source.segment i j (restrict b ι))) =
    h.target.segment i j (restrict c (MonoidHom.snd F H)) at eq
  rw [h.fixes,← Integral.pull_segment h.attach,← Integral.pull_segment h.forget] at eq
  exact eq

end CatLib.Frobenius.Hodge
