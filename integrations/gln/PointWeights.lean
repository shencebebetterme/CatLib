/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:32:04 +08:00
-/
import integrations.gln.PointVanishing
import integrations.gln.AffineChebotarev

/-! # Leading eigenclasses are unramified on the entire open

The test uses the absolute Galois group at the generic point.
A large Frobenius eigenvalue first kills the residue at each
divisor. The finite-quotient argument then kills the value on
each point stabilizer.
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
namespace Geometric
open Valuations FrobeniusElementExistence₄ adicCocycles Module

theorem inclusion (R : Type) [CommRing R] [IsDomain R] :
    NormalInclusion (G0 R).subtype :=
  ⟨continuous_subtype_val,Subtype.val_injective,by rw [Subgroup.range_subtype]; infer_instance⟩

variable {k J V : Type} [Field k] [Finite k] [Finite J] {ℓ t : ℕ} [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ (FractionFieldGaloisGroup (MvPolynomial J k)) V}
    {d : MvPolynomial J k} {a : FractionFieldGaloisGroup (MvPolynomial J k)}

local notation "Poly₀" => MvPolynomial J k
local notation "Gal₀" => FractionFieldGaloisGroup Poly₀
local notation "inc" => Subgroup.subtype (G0 Poly₀)

theorem degree (hl : (ℓ : k) ≠ 0) {g : Gal₀} {n : ℕ} (h : At k d n g) : Deg k g n := by
  obtain ⟨x,hx,fr⟩ := h
  have nz : d ≠ 0 := fun e => hx (by rw [e,map_zero])
  exact deg_of pts_holds (l := ℓ) ⟨inferInstance,inferInstance,hl⟩
    ⟨nz,Affine.normal_open nz⟩ hx fr

omit [Finite k] [Finite J] in
theorem factor_degree {n : ℕ} (ha : Deg k a 1) {g : Gal₀} (h : Deg k g n) :
    ∃ b : G0 Poly₀, inc b * a^n = g := by
  have pow : Deg k (a^n) n := by simpa using deg_pow ha n
  let b : G0 Poly₀ := ⟨g*(a^n)⁻¹,fun x hx => by
    rw [AlgEquiv.mul_apply,h _ (fo _ hx),← pow _ (fo _ hx)]
    exact (a^n).apply_symm_apply x⟩
  exact ⟨b,inv_mul_cancel_right _ _⟩

variable [Fact t.Prime] [CharP k t]

theorem leading_vanishes (t : ℕ) [Fact t.Prime] [CharP k t] (ht : ℓ ≠ t)
    (ha : Deg k a 1) (c : PlaceContinuous κ.toRingHom ρ)
    (unr : ∀ g : Gal₀, At k d 0 g → ρ g = 1)
    (pure : ∀ n : ℕ+, ∀ g : Gal₀, At k d n g → PureAt ρ g)
    {z : adicCocycles κ.toRingHom (pull ρ inc)} {l : ℂ}
    (ev : End.HasEigenvector (((inclusion Poly₀).coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp (inclusion Poly₀).continuous) a) l (mkClass _ _ z))
    (large : middleRadius (Nat.card k) ≤ ‖l‖) :
    ∀ g : G0 Poly₀, At k d 0 g.val → eval g z = 0 := by
  have cop := (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : t.Prime)).mpr ht
  have hl : (ℓ : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k t]
    exact fun u => ht ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp u).symm
  have size : 1 < Nat.card k := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  refine point_vanishing hl (c.comp (inclusion Poly₀).continuous) z
    (fun g h => unr g h) ?_
  intro g hg
  obtain ⟨r,n,b,pt,e⟩ := hg.relation k t
  obtain ⟨x,rfl⟩ := factor_degree ha (degree hl pt)
  exact (inclusion Poly₀).wild_vanish cop c ev size large (unr g r) n.pos e (pure n _ pt)

end Geometric
open Lean in
run_cmd do
  for name in [``Geometric.neighborhood, ``Geometric.Neighborhood.trivial, ``Geometric.point_vanishing,
      ``Geometric.leading_vanishes] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
