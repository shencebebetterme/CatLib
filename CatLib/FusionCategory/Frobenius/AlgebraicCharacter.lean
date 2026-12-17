/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:54:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NilpotentConnection
public import CatLib.FusionCategory.Frobenius.AffineTriangle
public import CatLib.FusionCategory.Frobenius.FullParabolic

/-! # Algebraicity of characters from parabolic rigidity

Differentiating an action gives a cocycle for conjugation. At a
quasi-unipotent element we may change the connection so that the
cocycle vanishes on a positive power. Rigidity then makes the
original connection correctable on the entire group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Module

namespace Connection
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {D : Derivation ℤ ℂ ℂ}
open groupCohomology

variable {G : Type} [Group G] (ρ : Representation ℂ G V) {f w : V →+ V}

def cocycle (h : Along D f) : cocycles₁ (Rep.of (ρ.linHom ρ)) := by
  refine ⟨fun g => defect h h (ρ g) * ρ g⁻¹, (mem_cocycles₁_iff _).mpr ?_⟩
  intro g k
  apply LinearMap.ext
  intro v
  change f (ρ (g*k) (ρ (g*k)⁻¹ v)) - ρ (g*k) (f (ρ (g*k)⁻¹ v)) =
    ρ g (f (ρ k (ρ k⁻¹ (ρ g⁻¹ v))) - ρ k (f (ρ k⁻¹ (ρ g⁻¹ v)))) +
    (f (ρ g (ρ g⁻¹ v)) - ρ g (f (ρ g⁻¹ v)))
  rw [Representation.self_inv_apply,Representation.self_inv_apply,Representation.self_inv_apply,
    mul_inv_rev,map_mul,map_mul,End.mul_apply,End.mul_apply,map_sub]
  abel

theorem cocycle_apply (h : Along D f) (g : G) (v : V) :
    cocycle ρ h g v = f v - ρ g (f (ρ g⁻¹ v)) := by
  change f (ρ g (ρ g⁻¹ v)) - _ = _
  rw [Representation.self_inv_apply]

theorem cocycle_change (h : Along D f) (k : Along D w) (g : G) :
    cocycle ρ h g = cocycle ρ k g +
      (ρ.linHom ρ g (defect h k 1) - defect h k 1) := by
  apply LinearMap.ext
  intro v
  change cocycle ρ h g v = cocycle ρ k g v +
    (ρ g (w (ρ g⁻¹ v) - f (ρ g⁻¹ v)) - (w v - f v))
  rw [cocycle_apply,cocycle_apply,map_sub]
  abel

theorem invariant (h : Along D f) (g : G) :
    cocycle ρ h g = 0 ↔ ∀ v, f (ρ g v) = ρ g (f v) := by
  constructor
  · intro e v
    have eq := cocycle_apply ρ h g (ρ g v)
    rw [e,Representation.inv_self_apply] at eq
    exact sub_eq_zero.mp eq.symm
  intro e
  apply LinearMap.ext
  intro v
  rw [cocycle_apply,← e,Representation.self_inv_apply,sub_self]; rfl

variable [FiniteDimensional ℂ V]

theorem local_exact (h : Along D f) (g : G) (hg : QuasiUnipotent ρ g) :
    ∃ x, cocycle ρ h g = ρ.linHom ρ g x - x := by
  obtain ⟨m,hm,n,hn⟩ := hg
  obtain ⟨w,k,c⟩ := commute_pow D _ n hn
  have z : cocycle ρ k (g^m) = 0 := by
    apply (invariant ρ k _).mpr
    intro v
    have e := c v
    rw [LinearMap.sub_apply,LinearMap.sub_apply,End.one_apply,End.one_apply,map_sub] at e
    exact sub_left_inj.mp e
  obtain ⟨x,hx⟩ := AffineTriangle.exact_at _ hm (cocycle ρ k) g z
  refine ⟨x + defect h k 1,?_⟩
  rw [cocycle_change ρ h k,hx,map_add,add_sub_add_comm]

theorem global_along (D : Derivation ℤ ℂ ℂ) {S : Set G}
    (quasi : ∀ g ∈ S, QuasiUnipotent ρ g) (rig : Parabolic S (Rep.of (ρ.linHom ρ))) :
    ∃ f : V →+ V, Along D f ∧ ∀ g v, f (ρ g v) = ρ g (f v) := by
  let h := coord_along D V
  obtain ⟨x,hx⟩ := (H1π_eq_zero_iff (cocycle ρ h)).mp
    (rig _ (fun g hg => local_exact ρ h g (quasi g hg)))
  refine ⟨_,h.corrected x,fun g => (invariant ρ (h.corrected x) g).mp ?_⟩
  apply LinearMap.ext
  intro v
  have a : ρ.linHom ρ g x - x = cocycle ρ h g := congrFun hx g
  have b := DFunLike.congr_fun a v
  rw [cocycle_apply] at b ⊢
  change ρ g (x (ρ g⁻¹ v)) - x v = _ at b
  change coord D V v + x v - ρ g (coord D V (ρ g⁻¹ v) + x (ρ g⁻¹ v)) = 0
  rw [map_add,add_sub_add_comm,← b]
  abel

end Connection

/-- No hypothesis on determinant, irreducibility or the number of generators. -/
theorem algebraic_character {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {S : Set G}
    (quasi : ∀ g ∈ S, QuasiUnipotent ρ g) (rig : Parabolic S (Rep.of (ρ.linHom ρ)))
    (g : G) : IsAlgebraic ℚ (LinearMap.trace ℂ V (ρ g)) := by
  apply algebraic_of_derivations
  intro D
  obtain ⟨f,h,e⟩ := Connection.global_along ρ D quasi rig
  exact Connection.trace_zero h _ (e g)

open ColoredBraid Sphere in
theorem configuration_algebraic {I : Type*} {n : ℕ} {w : Fin n → I}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)
    (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (traceZero ρ).toRepresentation))
    (g : stabilizer w) : IsAlgebraic ℚ (LinearMap.trace ℂ V (ρ g)) :=
  algebraic_character ρ quasi ((parabolic_iff_traceZero ρ).mpr rig) g

end CatLib.Frobenius.External
