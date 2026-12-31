/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:09:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArcSeparation
public import CatLib.FusionCategory.Frobenius.FixedNormalization

/-! # A criterion for unramifiedness by additive arcs -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {J k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {D : MvPolynomial J k} {H : Subgroup (Deck (MvPolynomial J k))}
local notation "R₀" => MvPolynomial J k
local notation "K₀" => FractionRing R₀
local notation "L₀" => Sep R₀
local notation "S₀" => LiftRing R₀
local notation "inc" => algebraMap R₀ S₀

theorem equation (p : ℕ) [Fact p.Prime] [CharP k p] (s : LiftRing R₀) (n : ℕ) :
    ∃ (b : R₀) (P : R₀[X]), b ≠ 0 ∧ eval₂ inc (s^(p^n)) P = inc b ^ (p^n) * s := by
  have : CharP K₀ p := charP_of_injective_algebraMap
    (IsFractionRing.injective R₀ K₀) p
  obtain ⟨b,P,m,h⟩ := clear (R := R₀) (p := p) s.val (Algebra.IsSeparable.isSeparable K₀ _) n
  let y := (LiftRing R₀).val
  refine ⟨b,P,m,Subtype.ext ?_⟩
  change y.toRingHom (eval₂ inc (s^(p^n)) P) = y.toRingHom (inc b ^ (p^n) * s)
  rw [hom_eval₂,map_pow,map_mul,map_pow]
  exact h

/-- The Taylor coefficients of every invariant integral function need
only be integral on the specified open. -/
theorem inertia_le [IsIntegrallyClosed (MvPolynomial J k)] [H.Normal]
    (hc : IsClosed (H : Set (Deck R₀)))
    (reg : ∀ s, Fixed H s → Regular p inc D s) :
    (NormalExtension.generic R₀).inertia D ⊆ (H : Set (Deck R₀)) := by
  intro (g : Deck R₀) hg
  obtain ⟨F,_,y,good,fy⟩ := inertia_witness hg
  by_contra outside
  obtain ⟨s,hs,m⟩ := detect hc outside
  have fm : Fixed H (s - g • s) := fun h hh => by rw [smul_sub,hs h hh,hs.conj g h hh]
  obtain ⟨b,nz,a,ha,eq⟩ := fm.multiple (sub_ne_zero.mpr (Ne.symm m))
  let σ := MulSemiringAction.toRingHom (Deck R₀) S₀ g
  have base : σ.comp inc = inc := RingHom.ext (deck_base g)
  have fixed : y.comp σ = y := RingHom.ext fy
  have : CharP K₀ p := charP_of_injective_algebraMap
    (IsFractionRing.injective R₀ K₀) p
  have : CharP L₀ p := charP_of_injective_algebraMap (algebraMap K₀ L₀).injective p
  exact nz (separate (b := b) K₀ (LiftRing R₀).val.toRingHom Subtype.val_injective
    rfl σ base y good fixed (reg s hs) (reg a ha) eq)

end CatLib.Frobenius.External.Companion.Affine.Jets
