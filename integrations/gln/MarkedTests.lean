/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:01:21 +08:00
-/
import integrations.gln.Fibrations
import integrations.gln.Slicing
import integrations.gln.Ordering

/-! # Reduction to geometric tests on specified braid groups

Use the Galois action at a place of residue characteristic t. The open
group, the map imposing meridian powers, and the Frobenius square are
all constructed. What remains is to realize the tests by curves and
identify the relevant point classes.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion Filter Braids
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G : Type} [Group G] {S : Set G} {r e t p ℓ : ℕ} [Fact p.Prime]
  {M : MarkedFrobenius S r t} {A : M.OpenAction e} {U : M.QuotientAction e}
  {X : FrobeniusPoints U.Total}

/-- The point set of the open tower can be different from that on the
quotient. Only its image in the quotient is used. -/
structure MarkedTests (M : MarkedFrobenius S r t) (A : M.OpenAction e)
    (U : M.QuotientAction e) (X : FrobeniusPoints U.Total) (p ℓ : ℕ) [Fact p.Prime] : Prop where
  listed : Listed X
  slicing : Slicing X p ℓ
  tower : CurveTower (A := ProfiniteGrp.of U.Total) p ℓ X.forward
  vertical : ∃ E : Set (A.Total × ℕ), CohomologyTower (B := primeCompletion G t)
    (A := ProfiniteGrp.of A.Total) t (t^e) A.embed E A.lift ∧
    ∀ x d, (x,d) ∈ E → (M.push A U x)⁻¹ ∈ X.forward
  boundary : ∀ x ∈ mark G t '' S, ∃ b,
    frobeniusPower M.openAction e x = b*x^(t^e)*b⁻¹ ∧
    BoundaryPoint t X.forward ((U.embed (M.projection b))⁻¹ * U.lift)⁻¹
  sphere : DetectingSphere U.embed X.forward t (t^e) U.lift

/-- The tower field can also be supplied by `LocalPair.ordered_tower`. -/
theorem MarkedTests.fibrations [Fact ℓ.Prime] (h : MarkedTests M A U X p ℓ) (ht : t.Prime) (he : 0 < e) :
    Fibrations U X p ℓ t := by
  obtain ⟨E,tower,pts⟩ := h.vertical
  have F := M.square A U
  obtain ⟨curves,cover,bounded⟩ := h.slicing.curves h.listed
  refine ⟨curves,cover,bounded,h.tower,t^e,Nat.one_lt_pow he.ne' ht.one_lt,
    primeCompletion G t,ProfiniteGrp.of A.Total,A.embed,M.projection,M.push A U,F,
    mark G t '' S,r,E,A.lift,M.kernel,pts,?_,tower,?_⟩
  · intro x hx
    obtain ⟨b,hb,point⟩ := h.boundary x hx
    refine ⟨b,(M.boundary_action A x).trans hb,?_⟩
    rw [map_mul,map_inv,M.push_lift]
    exact point
  rw [M.push_lift]
  exact h.sphere

def Tested (S : Set G) (r e ℓ : ℕ) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
    ∃ᶠ t : ℕ in atTop, t.Prime ∧ ∃ (M : MarkedFrobenius S r t)
      (A : M.OpenAction e) (U : M.QuotientAction e) (X : FrobeniusPoints U.Total),
      MarkedTests M A U X p ℓ

theorem Tested.models [Fact ℓ.Prime] (h : Tested S r e ℓ) (he : 0 < e) : Models S r e ℓ := by
  refine h.mono fun p ⟨hp,tests⟩ => ⟨hp,tests.mono ?_⟩
  rintro t ⟨ht,M,A,U,X,g⟩
  refine ⟨primePowerGroup S r t,primeToMap _ t,M.quotientAction,ht,primeToMap_continuous,
    primeToMap_surjective,primeToMap_covers ht,fun V => ?_⟩
  obtain rfl := U.unique V
  exact ⟨X,g.fibrations ht he⟩

/-- The tests concern the groups constructed from one local pair. They
may be realized after choosing a place of reduction. -/
def ConfigurationTests : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I) (r e ℓ : ℕ),
    0 < r → 0 < e → ℓ.Prime →
      ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
        ∃ᶠ t : ℕ in atTop, ∃ (_ : Fact t.Prime) (ι : ℂ ≃+* ℂ_[t]) (L : LocalPair ι)
          (A : (L.model w r).OpenAction e) (U : (L.model w r).QuotientAction e)
          (X : FrobeniusPoints U.Total), MarkedTests (L.model w r) A U X p ℓ

theorem ConfigurationTests.models (h : ConfigurationTests) : ConfigurationModels := by
  intro I n hn w r e ℓ hr he prime
  have : Fact ℓ.Prime := ⟨prime⟩
  apply Tested.models _ he
  refine (h hn w r e ℓ hr he prime).mono fun p ⟨hp,f⟩ => ⟨hp,f.mono ?_⟩
  rintro t ⟨ht,ι,L,A,U,X,test⟩
  exact ⟨ht.out,L.model w r,A,U,X,test⟩

theorem theorem11_of_marked (arithmetic : ConfigurationTests) (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  theorem11_of_fibrations arithmetic.models three sec inj

open Lean in
run_cmd do
  for name in [``PointClasses.high, ``PointClasses.common, ``Slicing.through,
      ``Slicing.curves, ``MarkedTests.fibrations, ``Tested.models, ``ConfigurationTests.models,
      ``theorem11_of_marked] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
