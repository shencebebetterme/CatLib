/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:13:49 +08:00
-/
import integrations.gln.DirectImages

/-! # Transfer from the generic fiber to the total field

Leading classes factor through the quotient by open vertical
inertia. Choose the lift of Frobenius fixing the section before
applying the exact sequence of cohomology.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
variable {k V W : Type} [Field k] [Finite k]
    {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {A J : Type} [CommRing A] [IsDomain A] [Algebra k A] [Finite J]
    [Algebra A (MvPolynomial J k)] {P : Projection A (MvPolynomial J k)}
    {b : MvPolynomial J k}
local notation "Poly₀" => MvPolynomial J k
local notation "Gal₀" => FractionFieldGaloisGroup (MvPolynomial J k)
local notation "Q₀" => P.group b
local notation "π₀" => RelativeGroup.π (P.group b)
local notation "D₀" => G0 A
local notation "N₀" => Geometric.inclusion A
local notation "rad₀" => middleRadius (Nat.card k)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 300000

omit [Algebra k A] in
theorem field_bound (t : ℕ) [Fact t.Prime] [CharP k t] (hl : ℓ ≠ t)
    (P : Projection A Poly₀) {τ : Representation ℂ (P.group b).Total W}
    (d : PlaceContinuous ι.toRingHom τ)
    (unr : Unram k b (pull τ (P.group b).π))
    (pure : PureOver (points k b) (pull τ (P.group b).π))
    {g : Gal₀} (dg : Deg k g 1)
    (z : ((P.group b).square P.geometric).target.Below d ((P.group b).π g) rad₀) :
    (Geometric.inclusion Poly₀).Below (((P.group b).square P.geometric).cont d) g rad₀ := by
  let F := (P.group b).square P.geometric
  apply F.below_of_image d g z
  intro l x ev large
  obtain ⟨y,rfl⟩ := adicCocycles.onto x
  apply F.mem_range_of_residues ((P.group b).factor_geom P.geometric t)
    ((Nat.coprime_primes Fact.out Fact.out).mpr hl) y
  intro a ha
  exact Geometric.leading_vanishes t hl dg (F.cont d) unr
    (fun n u w => pure u n ⟨n.pos,w⟩) ev large a (P.inertia b k _ ha)

omit [Finite k] [Finite J] [FiniteDimensional ℂ V] in
theorem change_lift {ρ : Representation ℂ Gal₀ V} (c : PlaceContinuous κ.toRingHom ρ)
    {g h : Gal₀} (dg : Deg k g 1) (dh : Deg k h 1)
    (z : (Geometric.inclusion Poly₀).Below c g rad₀) :
    (Geometric.inclusion Poly₀).Below c h rad₀ := by
  obtain ⟨x,e⟩ := Geometric.factor_degree dg dh
  rw [pow_one] at e
  rw [← e]
  exact NormalInclusion.Below.lift (c := c) (Geometric.inclusion Poly₀) z x

theorem DirectImages.field (t : ℕ) [Fact t.Prime] [CharP k t] (hl : ℓ ≠ t)
    (h : DirectImages k P b κ ι)
    (base : Comparison k A κ ι) (fixed : Invariants k A κ ι)
    (split : (Q₀).Splits D₀)
    {ρ : Representation ℂ Gal₀ V} {τ : Representation ℂ Gal₀ W}
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (pr : InvariantProjections ρ) (ps : InvariantProjections τ)
    (pair : PurePair k b ρ τ)
    (g : Gal₀) (dg : Deg k g 1) :
    (Geometric.inclusion Poly₀).Below c g rad₀ → (Geometric.inclusion Poly₀).Below d g rad₀ := by
  obtain ⟨α,u,rfl⟩ := (Q₀).factor c (fun x m => pair.left x (P.inertia b k _ m))
  obtain ⟨β,v,rfl⟩ := (Q₀).factor d (fun x m => pair.right x (P.inertia b k _ m))
  obtain ⟨a,e,S,w⟩ := split g
  have da := (P.degree k a 1).mp ((show P.q a = P.q g from e).symm ▸ (P.degree k g 1).mpr dg)
  intro z
  apply change_lift d da dg
  apply field_bound t hl P v pair.right pair.pure' da
  apply h.step base fixed S u v ((Q₀).projections pr) ((Q₀).projections ps) pair a da w
  exact ((Q₀).square P.geometric).below_descends u a (change_lift c dg da z)

end Relative
end CatLib.Frobenius.Gln
