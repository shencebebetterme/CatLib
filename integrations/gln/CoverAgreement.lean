/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:02:05 +08:00
-/
import integrations.gln.CurveBaseChange
import integrations.gln.CurvePure
import CatLib.FusionCategory.Frobenius.PowerCharacters
import CatLib.FusionCategory.Frobenius.AdicUnitRoots

/-! # Comparing a companion with its pullback to a cover

We construct a companion on the cover independently. Agreement on
a dense set determines its character on the whole open subgroup.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory FunctionFieldLFunctionRoots
open CommonElement ClosureIdentification
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k K k' K' : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Field k'] [Finite k'] [Field K'] [Algebra k' K']
  {p t ℓ : ℕ} [Fact p.Prime] [Fact t.Prime] [Fact ℓ.Prime] [CharP k t] [CharP k' t]
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ τ : Representation ℂ (GK K) V}
  {v z : P k K} {x y : GK K}

theorem good_companion (lc : LC) (k0 : K0) (global : B.IsFunField k K)
    (hp : (p : k) ≠ 0) (hl : (ℓ : k) ≠ 0) (c : PlaceContinuous κ.toRingHom ρ)
    {S : Set (P k K)} (few : S.Finite)
    (h : ∀ v ∉ S, ∀ g ∈ (places k K).inertia v, ρ g = 1)
    (hx : x ∈ (places k K).frobenius v) (u : UnitsAt ι.toRingHom ρ x) :
    ∃ τ : Representation ℂ (GK K) V, PlaceContinuous ι.toRingHom τ ∧
      ∀ z : P k K, (∀ i ∈ (places k K).inertia z, ρ i = 1) →
        (∀ i ∈ (places k K).inertia z, τ i = 1) ∧
        ∀ y ∈ (places k K).frobenius z, (ρ y).charpoly = (τ y).charpoly := by
  let e := (κ.symm.trans ι).toRingHom
  have unit : ∀ z ∈ ((localSystem c).ρ x).val.charpoly.roots, ‖e z‖ = 1 := by
    intro z hz
    change z ∈ (matrixPlace V κ (ρ x)).charpoly.roots at hz
    rw [matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map] at hz
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    change ‖ι (κ.symm (κ a))‖ = 1
    rw [RingEquiv.symm_apply_apply]
    exact u a ha
  obtain ⟨M,t,w⟩ := transfer_reducible lc k0 global hp hl e (localSystem c)
    (system_finite c few h) hx unit
  obtain ⟨τ,ct,l⟩ := representation_of_matrices (V := V) ι M t
  refine ⟨τ,ct,fun j hj => ⟨fun i hi => ?_,fun y hy => ?_⟩⟩
  · apply (matrixPlace V ι).injective
    rw [l,(w j (unram_local c hj)).1 _ hi,Units.val_one,map_one]
  have eq := (w j (unram_local c hj)).2 y hy
  rw [← l y] at eq
  exact matrixPlace.compare_roots κ ι (ρ y) (τ y) eq

theorem agree_dense {D : Type} [Group D] [TopologicalSpace D] {s : Set D} (dense : Dense s)
    {α β : Representation ℂ D V} (a : PlaceContinuous ι.toRingHom α)
    (b : PlaceContinuous ι.toRingHom β)
    (e : ∀ x ∈ s, (α x).charpoly = (β x).charpoly) (x : D) :
    (α x).charpoly = (β x).charpoly := by
  apply charpoly_of_character
  funext y
  apply ι.injective
  have h := isClosed_eq (a (LinearMap.trace ℂ V)) (b (LinearMap.trace ℂ V))
  exact closure_minimal (fun x hx => congrArg ι (character_of_charpoly (e x hx))) h (dense y)

variable {H : Subgroup (GK K)} (T : Tr K' H)

include t in
theorem agree_cover (lc : LC) (k0 : K0) (a : B.IsFunField k K) (b : B.IsFunField k' K')
    (hp : (p : k') ≠ 0) (hl : (ℓ : k') ≠ 0) (o : IsOpen (H : Set (GK K)))
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    {S : Set (P k K)} (few : S.Finite)
    (agree : ∀ v ∉ S, ∀ x ∈ (places k K).frobenius v, (ρ x).charpoly = (τ x).charpoly)
    (un : ∀ u : P k' K', ∀ x ∈ (places k' K').inertia u, ρ (restriction T x) = 1)
    (pure : ∀ v ∉ S, ∀ x ∈ (places k K).frobenius v, PureAt ρ x)
    {g : GK K'} (fr : restriction T g ∈ (places k K).frobenius v) :
    (ρ (restriction T g)).charpoly = (τ (restriction T g)).charpoly ∧
      PureAt ρ (restriction T g) := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have dense := cover_dense T a o few
  obtain ⟨z,s,hs,hz⟩ := dense.nonempty
  obtain ⟨w,hw⟩ := cover_frobenius T a b hz
  have unit : UnitsAt ι.toRingHom (pull ρ (restriction T)) z := by
    change UnitsAt _ ρ (restriction T z)
    unfold UnitsAt
    rw [agree s hs _ hz]
    exact d.unitsAt _
  have ct : PlaceContinuous κ.toRingHom (pull ρ (restriction T)) := c.comp (restriction_cont T)
  obtain ⟨π,cp,poly⟩ := good_companion lc k0 b hp hl ct Set.finite_empty
    (fun u _ => un u) hw unit
  obtain ⟨u,hu⟩ := cover_frobenius T a b fr
  refine ⟨((poly u (un u)).2 _ hu).trans ?_,pure_at_good (ρ := pull ρ (restriction T)) lc k0 b hp ct Set.finite_empty
    (fun u _ => un u) hw (pure s hs _ hz) (un _) hu⟩
  apply agree_dense dense cp (β := pull τ (restriction T)) (d.comp (restriction_cont T))
  rintro x ⟨z,hz,m⟩
  obtain ⟨r,hr⟩ := cover_frobenius T a b m
  exact ((poly r (un r)).2 x hr).symm.trans (agree z hz _ m)

open Lean in
run_cmd do
  for name in [``good_companion, ``agree_dense, ``agree_cover] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
