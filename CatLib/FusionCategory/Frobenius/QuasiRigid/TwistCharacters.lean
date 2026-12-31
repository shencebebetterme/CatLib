/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:38:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.FiniteRange
public import CatLib.FusionCategory.Frobenius.CompanionReduction

/-! # Quasi-unipotent local conditions for colored braids

In a fixed rank and for a fixed exponent making every disk twist unipotent, there are only finitely many irreducible parabolically rigid characters with finite determinant.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open External External.Companion Module ColoredBraid Sphere
variable {I : Type*} {n : ℕ} {V G : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem unipotent_power {R : Type*} [Ring R] {a : R} (h : IsNilpotent (a - 1)) (m : ℕ) :
    IsNilpotent (a ^ m - 1) := by
  rw [← geom_sum_mul]
  exact (Commute.sum_left _ _ _ fun i _ =>
    ((Commute.refl a).pow_left i).sub_right (Commute.one_right _)).isNilpotent_mul_left h

theorem unipotent_conjugate {σ : Representation ℂ G V} {x : G} (h : IsNilpotent (σ x - 1))
    (g : G) : IsNilpotent (σ (g * x * g⁻¹) - 1) := by
  let u := σ.asGroupHom g
  have e : σ (g * x * g⁻¹) - 1 = u.val * (σ x - 1) * ↑u⁻¹ := by
    rw [mul_sub,sub_mul,mul_one,Units.mul_inv,map_mul,map_mul]
    rfl
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [e,Units.conj_pow,hm,mul_zero,zero_mul]⟩

theorem uniform_quasi_period (w : Fin n → I) (σ : Representation ℂ (stabilizer w) V)
    (p : ∀ g ∈ twists (stabilizer w), QuasiUnipotent σ g) :
    ∃ r : ℕ, 0 < r ∧ ∀ g ∈ twists (stabilizer w), IsNilpotent (σ (g ^ r) - 1) := by
  obtain ⟨R,hR,sub,covers⟩ := finite_twist_classes w
  have := hR.to_subtype
  let := Fintype.ofFinite R
  choose m hm e using fun x : R => p x.val (sub x.property)
  refine ⟨∏ x, m x,Finset.prod_pos (fun x _ => hm x),?_⟩
  intro b hb
  obtain ⟨x,hx,g,rfl⟩ := covers b hb
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (⟨x,hx⟩ : R))
  rw [hk,conj_pow,pow_mul]
  apply unipotent_conjugate
  rw [map_pow]
  exact unipotent_power (e ⟨x,hx⟩) k

variable [FiniteDimensional ℂ V]

structure QuasiAdmissible (S : Set G) (r : ℕ) (σ : Representation ℂ G V) : Prop where
  irr : σ.IsIrreducible
  det : determinantFinite σ
  power : ∀ g ∈ S, IsNilpotent (σ (g ^ r) - 1)
  rig : Parabolic S (Rep.of (σ.linHom σ))

variable (V) in
def quasiFamily (S : Set G) (r : ℕ) : Set (G → ℂ) :=
  {χ | ∃ σ : Representation ℂ G V, QuasiAdmissible S r σ ∧ character σ = χ}

variable (V) in
theorem quasiFamily_finite (w : Fin n → I) {r : ℕ} (hr : 0 < r) :
    (quasiFamily V (twists (stabilizer w)) r).Finite := by
  obtain ⟨R,hR,sub,cov⟩ := finite_twist_classes w
  have := hR.to_subtype
  have := stabilizer_fg w
  let J := quasiFamily V (twists (stabilizer w)) r
  choose σ h e using (fun t : J => t.property)
  apply (finite_character_range (S := R) σ (fun j => parabolic_conjugates (h j).rig cov)
    (fun g hg => ⟨r,hr,fun t => (h t).power g (sub hg)⟩)).subset
  exact fun χ hχ => ⟨⟨χ,hχ⟩,e ⟨χ,hχ⟩⟩

end CatLib.Frobenius.Deformation
