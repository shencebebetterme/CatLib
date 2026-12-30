/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:45:44 +08:00
-/
import integrations.gln.GenericMap
import CatLib.FusionCategory.Frobenius.ShrinkWeights
import CatLib.FusionCategory.Frobenius.LeadingBounds

/-! # Leading eigenvectors of the geometric Galois group

For a pure system unramified on an affine open, the strict bound
for all eigenvectors on that open is equivalent to the same bound
at the generic point. No constructibility hypothesis on the full
first cohomology of the field is used.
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
open External.Companion.Affine Affine.NormalExtension Valuations SpecializationOpenStabilizer
variable {k J : Type} [Field k] [Finite k] [IsIntegrallyClosed (MvPolynomial J k)]
    {d : MvPolynomial J k} {C : Constants (generic (MvPolynomial J k)) k}
    [Finite J] {p ℓ t : ℕ} [Fact t.Prime] [CharP k t] [Fact ℓ.Prime] [Fact p.Prime]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
local notation "Poly₀" => MvPolynomial J k
local notation "Gal₀" => FractionFieldGaloisGroup Poly₀
local notation "inc" => Subgroup.subtype (G0 Poly₀)
local notation "X₀" => OpenChart.full C d

theorem below_iff (t : ℕ) [Fact t.Prime] [CharP k t] (hp : p ≠ t)
    {a : Gal₀} (ha : Deg k a 1) {ρ : Representation ℂ (X₀).A V}
    (c : PlaceContinuous κ.toRingHom ρ)
    (pure : ∀ n : ℕ+, ∀ g : Gal₀, At k d n g → PureAt ρ (project X₀ g)) :
    (inclusion Poly₀).Below ((square X₀).cont c) a (middleRadius (Nat.card k)) ↔
      (X₀).inclusion.Below c (project X₀ a) (middleRadius (Nat.card k)) := by
  refine ⟨(square X₀).below_descends c a,fun b => (square X₀).below_of_image c a b ?_⟩
  intro l x ev large
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  apply (square X₀).mem_range_of_residues (generates t C d)
    ((Nat.coprime_primes Fact.out Fact.out).mpr hp) z
  apply leading_vanishes t hp ha ((square X₀).cont c) _ pure ev large
  intro g e
  exact (congrArg ρ (project_zero X₀ t e)).trans (map_one ρ)

/-- The field-level comparison at a single open. The unramified
condition uses only degree zero and the other tests use positive
arithmetic Frobenius powers. -/
def Compares (k J : Type) [Field k] (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (d : MvPolynomial J k) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (FractionFieldGaloisGroup (MvPolynomial J k)) V}
    {τ : Representation ℂ (FractionFieldGaloisGroup (MvPolynomial J k)) W}
    (c : PlaceContinuous κ.toRingHom ρ) (v : PlaceContinuous ι.toRingHom τ),
    InvariantProjections ρ → InvariantProjections τ →
    (∀ g, At k d 0 g → ρ g = 1) → (∀ g, At k d 0 g → τ g = 1) →
    (∀ n : ℕ+, ∀ g, At k d n g → PureAt ρ g) →
    (∀ n : ℕ+, ∀ g, At k d n g → PureAt τ g) →
    (∀ n : ℕ+, ∀ g, At k d n g → (ρ g).charpoly = (τ g).charpoly) →
    ∀ a, Deg k a 1 →
      (inclusion (MvPolynomial J k)).Below c a (middleRadius (Nat.card k)) →
      (inclusion (MvPolynomial J k)).Below v a (middleRadius (Nat.card k))

theorem Compares.chart (h : Compares k J κ ι d) (hp : p ≠ t) (hl : ℓ ≠ t)
    (b : ∃ n : ℕ+, Nonempty (Point d t n)) {a : (X₀).A}
    (da : (X₀).d a = External.Companion.frobenius) :
    (X₀).inclusion.ComparesBounds κ.toRingHom ι.toRingHom
      (((X₀).unramified.classes t).tests b).forward a (middleRadius (Nat.card k)) := by
  intro V W _ _ _ _ _ _ ρ τ c v pr ps ur us eq
  obtain ⟨g,rfl⟩ := project_surj X₀ a
  have dg := (project_degree X₀ (n := 1) (g := g)).mp (by rw [pow_one,da])
  have s (n : ℕ+) (x : Gal₀) (m : At k d n x) : PureAt ρ (project X₀ x) := by
    simpa only [inv_inv] using (ur _ (test X₀ b m)).inv
  have u (n : ℕ+) (x : Gal₀) (m : At k d n x) : PureAt τ (project X₀ x) := by
    simpa only [inv_inv] using (us _ (test X₀ b m)).inv
  rw [← below_iff t hp dg c s,← below_iff t hl dg v u]
  refine h ((square X₀).cont c) ((square X₀).cont v)
    (.of_surjective (project_surj X₀) pr) (.of_surjective (project_surj X₀) ps)
    (fun x m => (congrArg ρ (project_zero X₀ t m)).trans (map_one _))
    (fun x m => (congrArg τ (project_zero X₀ t m)).trans (map_one _)) s u ?_ g dg
  intro n x m
  have e := matching_inverse (eq _ (test X₀ b m))
  rw [inv_inv] at e
  exact e

end Geometric
end CatLib.Frobenius.Gln
