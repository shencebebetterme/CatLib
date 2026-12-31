/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:37:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.FiniteCharacters

/-! # Changing the basis and the peripheral representatives

Parabolic rigidity is invariant under isomorphism. One representative per conjugacy class suffices for the local test.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

open Axes Module Growth.Torus groupCohomology External Filter
variable {G D J : Type} [Group G] [Group.FG G] [Fintype D] [DecidableEq D] {S : Set G}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable {R : Representation ℂ G V} {Q : Representation ℂ G W}

omit [Group.FG G] in
theorem parabolic_transport (e : End ℂ V ≃ₐ[ℂ] End ℂ W) (d : ∀ g, e (R g) = Q g)
    (h : Parabolic S (Rep.of (R.linHom R))) : Parabolic S (Rep.of (Q.linHom Q)) := by
  refine h.retract e.symm.toLinearMap e.toLinearMap ?_ ?_ e.apply_symm_apply
  · intro g x
    change e.symm (Q g * (x * Q g⁻¹)) = R g * (e.symm x * R g⁻¹)
    rw [← d,← d,map_mul,map_mul,e.symm_apply_apply,e.symm_apply_apply]
  intro g x
  change e (R g * (x * R g⁻¹)) = Q g * (e x * Q g⁻¹)
  rw [map_mul,map_mul,d,d]

omit [Group.FG G] in
theorem parabolic_conjugates {T : Set G} {E : Rep.{0} ℂ G}
    (h : Parabolic S E) (cov : ∀ b ∈ S, ∃ x ∈ T, ∃ g : G, b = g * x * g⁻¹) : Parabolic T E := by
  intro b hb
  apply h b
  intro a ha
  obtain ⟨x,hx,g,rfl⟩ := cov a ha
  obtain ⟨v,hv⟩ := hb _ hx
  refine ⟨E.ρ g v - b g,?_⟩
  have u := (mem_cocycles₁_iff b).mp b.2
  have p := u (g*x*g⁻¹) g
  rw [inv_mul_cancel_right,u,hv,map_sub] at p
  rw [map_sub,← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul E.ρ g x,Module.End.mul_apply]
  rw [← sub_eq_iff_eq_add'.mpr p]
  abel

variable [FiniteDimensional ℂ V]

theorem finite_character_range [Finite S] (ρ : J → Representation ℂ G V)
    (rig : ∀ t, Parabolic S (Rep.of ((ρ t).linHom (ρ t))))
    (pow : ∀ g ∈ S, ∃ r : ℕ, 0 < r ∧ ∀ t, IsNilpotent (ρ t (g ^ r) - 1)) :
    (Set.range fun t g => LinearMap.trace ℂ V (ρ t g)).Finite := by
  let e := (finBasis ℂ V).equivFun
  let a := LinearEquiv.conjAlgEquiv ℂ e
  let σ (t : J) : Representation ℂ G (Fin (finrank ℂ V) → ℂ) := a.toMonoidHom.comp (ρ t)
  have h (t) : Parabolic S (Rep.of ((σ t).linHom (σ t))) :=
    parabolic_transport a (fun _ => rfl) (rig t)
  have p (g) (hg : g ∈ S) : ∃ r : ℕ, 0 < r ∧ ∀ t, IsNilpotent (σ t (g ^ r) - 1) := by
    obtain ⟨r,hr,b⟩ := pow g hg
    refine ⟨r,hr,fun t => ?_⟩
    have := (b t).map a
    rw [map_sub,map_one] at this
    exact this
  apply (GenericPoint.finite_range σ h p).subset
  rintro _ ⟨t,rfl⟩
  exact ⟨t,funext fun g => LinearMap.trace_conj' (ρ t g) e⟩

end CatLib.Frobenius.Deformation
