/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:57:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import CatLib.FusionCategory.Frobenius.TwistQuotient

/-! # Local coboundaries on the endomorphisms of a constituent -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open groupCohomology
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {S : Set G}

/-- A cocycle that restricts to a coboundary at each specified element
is a coboundary on the group. -/
def Parabolic (S : Set G) (A : Rep.{0} ℂ G) : Prop :=
  ∀ b : cocycles₁ A, (∀ g ∈ S, ∃ x : A, b g = A.ρ g x - x) → H1π A b = 0

theorem Parabolic.retract {E W : Rep.{0} ℂ G} (rigid : Parabolic S W)
    (i : E →ₗ[ℂ] W) (p : W →ₗ[ℂ] E)
    (hi : ∀ g x, i (E.ρ g x) = W.ρ g (i x))
    (hp : ∀ g y, p (W.ρ g y) = E.ρ g (p y)) (split : ∀ x, p (i x) = x) :
    Parabolic S E := by
  intro b hb
  let c : cocycles₁ W := ⟨fun g ↦ i (b g), (mem_cocycles₁_iff _).mpr fun g h ↦ by
    rw [(mem_cocycles₁_iff b).mp b.2, map_add, hi]⟩
  have hc : H1π W c = 0 := by
    apply rigid c
    intro g hg
    obtain ⟨x,hx⟩ := hb g hg
    refine ⟨i x,?_⟩
    change i (b g) = _
    rw [hx,map_sub,hi]
  obtain ⟨y, hy⟩ := (H1π_eq_zero_iff c).mp hc
  refine (H1π_eq_zero_iff b).mpr ⟨p y, ?_⟩
  funext g
  have h : W.ρ g y - y = i (b g) := congrFun hy g
  change E.ρ g (p y) - p y = b g
  rw [← hp, ← map_sub, h, split]

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

private def sandwich (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U) : Module.End ℂ U →ₗ[ℂ] Module.End ℂ V where
  toFun f := i ∘ₗ f ∘ₗ p
  map_add' _ _ := by simp_rw [LinearMap.add_comp,LinearMap.comp_add]
  map_smul' _ _ := by simp_rw [RingHom.id_apply,LinearMap.smul_comp,LinearMap.comp_smul]

private theorem sandwich_action {ρ : Representation ℂ G U} {σ : Representation ℂ G V}
    (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U)
    (hi : ∀ g x, i (ρ g x) = σ g (i x)) (hp : ∀ g y, p (σ g y) = ρ g (p y))
    (g : G) (z : Module.End ℂ U) :
    sandwich i p (ρ.linHom ρ g z) = σ.linHom σ g (sandwich i p z) := by
  apply LinearMap.ext
  intro v
  change i (ρ g (z (ρ g⁻¹ (p v)))) = σ g (i (z (p (σ g⁻¹ v))))
  rw [hi,hp]

/-- Endomorphisms of any invariant subspace are a direct summand
for conjugation when the ambient representation is semisimple. -/
theorem Parabolic.constituent {ρ : Representation ℂ G V}
    (rigid : Parabolic S (Rep.of (ρ.linHom ρ))) (ss : ρ.IsSemisimpleRepresentation)
    (A : Subrepresentation ρ) :
    Parabolic S (Rep.of (A.toRepresentation.linHom A.toRepresentation)) := by
  obtain ⟨p,hp,he⟩ := Constituent.split ss A
  let i := A.toSubmodule.subtype
  have hi : ∀ g x, i (A.toRepresentation g x) = ρ g (i x) := fun _ _ => rfl
  refine rigid.retract (sandwich i p) (sandwich p i)
    (sandwich_action _ _ hi he) (sandwich_action _ _ he hi) ?_
  intro z
  apply LinearMap.ext
  intro x
  change p (i (z (p (i x)))) = z x
  exact (hp _).trans (congrArg z (hp _))

end CatLib.Frobenius
