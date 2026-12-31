/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:36:31 +08:00
-/
import integrations.gln.LineLift

/-! # Finite arithmetic quotients and simultaneous Frobenius classes -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open HE FunctionFieldLFunctionRoots₂
variable {F K B I : Type} [Field F] [Field K] [Algebra (RatFunc K) (Cl (RatFunc F))]
    [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K] {p n r : ℕ} [Fact p.Prime] [CharP F p]
    [IsAlgClosed K] {N : OpenNormalSubgroup (GK (RatFunc F))}
    [Algebra K (extension K N)] [IsScalarTower K (RatFunc K) (extension K N)]
    [FiniteDimensional (RatFunc K) (extension K N)] [Algebra.IsSeparable (RatFunc K) (extension K N)]
    {W : ValuationSubring (Cl (RatFunc F))} {w : HPlace K (extension K N)}
    {φ : K ≃+* K} {g : GK (RatFunc F)}
local notation "Ω₀" => Cl (RatFunc F)
local notation "E₀" => extension K N

variable [Finite I] [Finite B] {a : I → F} {b : B → F} [CharP K p]

omit [Finite F] [Algebra.IsAlgebraic F K] [FiniteDimensional (RatFunc K) (extension K N)]
    [Finite I] [Finite B] in
theorem samples_free (avoid : ∀ i j, a i ≠ b j)
    (v : I → HPlace K E₀) (l : ∀ i, loc (v i) = some (algebraMap F K (a i))) :
    ∀ i, tag (algebraMap F K ∘ b) (v i) = none := by
  intro i
  rw [no_tag]
  intro j
  rw [l]
  cases j with
  | none => simp
  | some j => exact fun e => avoid i j ((algebraMap F K).injective (Option.some.inj e))

theorem frobenius_classes (H : Compatible F K) (power : ∀ x, φ x = x ^ Nat.card F)
    (ctrl : Control p n (centers (algebraMap F K ∘ b)) (algebraMap F K ∘ a) φ.toRingHom)
    (D : Bounds K E₀ p n (algebraMap F K ∘ b))
    (inj : Function.Injective a) (avoid : ∀ i j, a i ≠ b j)
    (size : sampleBound p n B < Nat.card I)
    (small : Nat.card (GK (RatFunc F) ⧸ N.toSubgroup) ≤ n) :
    ∃ u : I → GK (RatFunc F),
      (∀ i, u i ∈ (places F (RatFunc F)).frobenius (line (some (a i)))) ∧
      ∀ i j, quotient N (u i) = quotient N (u j) := by
  choose v hv using fun i => exists_above (E := E₀) (some (algebraMap F K (a i)))
  let P : Bounds.Points E₀ (algebraMap F K ∘ b) (algebraMap F K ∘ a) :=
    ⟨v,hv,samples_free avoid v hv⟩
  choose g q m h using fun i => lift_exists (p := p) H power (a i) (hv i)
  let Q := GK (RatFunc F) ⧸ N.toSubgroup
  have : CompactSpace (GK (RatFunc F)) := absoluteGaloisCompact_holds _
  have : Finite Q := inferInstanceAs (Finite (GK (RatFunc F) ⧸ N.toSubgroup))
  have eq := same_lift ctrl D P ((algebraMap F K).injective.comp inj) size
    (fun i => quotient N (g i)) small (fun i => H.aut N (m i)) (fun i => H.lift N (m i))
    h (fun i j => (H.detect N (m i) (m j)).mp)
  refine ⟨fun i => (g i)⁻¹,q,fun i j => ?_⟩
  rw [map_inv,map_inv,(H.detect N (m i) (m j)).mpr (eq i j)]

/-- All finite bad points have been marked over the finite field. -/
structure Tame (N : OpenNormalSubgroup (GK (RatFunc F))) (b : B → F) (r : ℕ) : Prop where
  orders : ∀ W : ValuationSubring (Cl (RatFunc F)), W ≠ ⊤ →
    ∀ g, InertAt g W → g^r ∈ N
  outside : ∀ W : ValuationSubring (Cl (RatFunc F)), W ≠ ⊤ →
    coord F (Cl (RatFunc F)) ∈ W →
    (∀ i, ¬ W.valuation (coord F _ - coeff F _ (b i)) < 1) →
    ∀ g, InertAt g W → g ∈ N

omit [Finite F] [Algebra.IsAlgebraic F K] [IsAlgClosed K] [CharP F p]
    [CharP K p] [Fact p.Prime] [Finite B]
    [Algebra K (extension K N)] [IsScalarTower K (RatFunc K) (extension K N)]
    [FiniteDimensional (RatFunc K) (extension K N)] [Algebra.IsSeparable (RatFunc K) (extension K N)] in
theorem Tame.extend (T : Tame N b r) (H : Compatible F K) :
    Ramified N (algebraMap F K ∘ b) r where
  orders := T.orders
  outside W z m h := T.outside W z m fun i => by simpa only [Function.comp_apply,H.base] using h i

omit [Algebra (RatFunc K) (Cl (RatFunc F))]
    [Algebra K (extension K N)] [IsScalarTower K (RatFunc K) (extension K N)]
    [FiniteDimensional (RatFunc K) (extension K N)] [Algebra.IsSeparable (RatFunc K) (extension K N)] in
theorem Tame.classes (T : Tame N b r) (away : ¬p ∣ r)
    (power : ∀ x, φ x = x ^ Nat.card F)
    (ctrl : Control p n (centers (algebraMap F K ∘ b)) (algebraMap F K ∘ a) φ.toRingHom)
    (inj : Function.Injective a) (avoid : ∀ i j, a i ≠ b j)
    (size : sampleBound p n B < Nat.card I)
    (small : Nat.card (GK (RatFunc F) ⧸ N.toSubgroup) ≤ n) :
    ∃ u : I → GK (RatFunc F),
      (∀ i, u i ∈ (places F (RatFunc F)).frobenius (line (some (a i)))) ∧
      ∀ i j, quotient N (u i) = quotient N (u j) := by
  obtain ⟨j,i,H,c⟩ := closure_tower F K
  obtain ⟨fd,sep,_⟩ := field_properties (RatFunc K) N
  let := ((algebraMap (RatFunc K) E₀).comp (algebraMap K (RatFunc K))).toAlgebra
  have : IsScalarTower K (RatFunc K) E₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact frobenius_classes H power ctrl (bounds H (T.extend H) away small) inj avoid size small

open Lean in
run_cmd do
  for name in [``Tame.classes, ``frobenius_classes, ``ramification,
      ``lift_exists] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.TameLine
