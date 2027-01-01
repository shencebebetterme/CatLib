/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:58:45 +08:00
-/
import integrations.gln.ChebotarevDegrees

/-! # Prescribing restrictions of Frobenius with a fixed degree

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). We use the separating elements and
good-place uniqueness of Valuations/FrobeniusPlaces/Chebotarev.lean,
requiring just the Frobenius lift at this degree.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open FunctionFieldChebotarev
open scoped TensorProduct
namespace Synchronous
open Filter IsLocalRing
open ChebotarevFrobeniusPlace FiniteConstantFieldAction FrobeniusIteration DecompositionResidueMap
open NonintegralCoefficientPlaces
variable {k E : Type} [Field k] [Finite k] [Field E] [Algebra k E]
    (T : IntermediateField E (Cl E)) [FiniteDimensional E T] [IsGalois E T]
    [Algebra k T] [IsScalarTower k E T]

theorem prescribe (f : B.IsFunField k E) (g : GK E)
    (fixed : ∀ x : T, IsAlgebraic k x → g x.val = x.val)
    {Z : Set (ValuationSubring E)} (hZ : Z.Finite) :
    ∀ᶠ t : ℕ in atTop, ∃ W : ValuationSubring (Cl E), below W ≠ ⊤ ∧ below W ∉ Z ∧
      Nat.card (ResidueField (below W)) = Nat.card k ^ degree k E T t ∧
      ∃ F : GK E, FrobAt F W ∧ g⁻¹ * F ∈ T.fixingSubgroup := by
  have sep (τ : T ≃ₐ[E] T) : ∃ a, τ ≠ 1 → τ a ≠ a := by
    by_cases e : τ = 1
    · exact ⟨0,fun h => (h e).elim⟩
    by_contra! bad
    exact e (AlgEquiv.ext fun y => (bad y).2)
  choose x hx using sep
  let σ := g.restrictNormal T
  have hσ (a : T) (b : IsAlgebraic k a) : σ a = a :=
    Subtype.ext ((restrict_coe g T a).trans (fixed a b))
  filter_upwards [geometric_classes f σ hσ (hZ.union (bad_fin T f x))] with t ht
  obtain ⟨v,⟨ne,w,e,_,r⟩,good,card⟩ := ht
  obtain ⟨W,l⟩ := exists_valuationSubring_comap_eq₆ (algebraMap T (Cl E)) w
  have hW : below W = v := by rw [← e,← l,comap_w]
  subst hW
  subst l
  have nt : W ≠ ⊤ := by
    rintro rfl
    apply ne
    ext y
    simp [below]
  have b : below W ∉ bad T x := fun h => good (.inr h)
  have := finite_residueField_below f W nt
  obtain ⟨F,u,p⟩ := exists_frobenius_algClosure_pow_card W 1
  simp only [pow_one] at p
  refine ⟨W,ne,fun h => good (.inl h),card,F,⟨u,p⟩,?_⟩
  have eq : F.restrictNormal T = σ := by
    refine uniq T x hx W b _ _ fun ρ τ => ?_
    let y := ρ (x τ)
    have m : (y : Cl E) ∈ W := (good_mem T x W b ρ τ).1
    have h := r y m
    rw [comap_valuation_lt_one_iff_map] at h
    let q := Nat.card (ResidueField (below W))
    have a : W.valuation (((σ y : T) : Cl E) - (y : Cl E)^q) < 1 := by simpa using h
    rw [restrict_coe]
    change W.valuation (F y - ((σ y : T) : Cl E)) < 1
    rw [show F y - ((σ y : T) : Cl E) = (F y - (y : Cl E)^q) -
      (((σ y : T) : Cl E) - (y : Cl E)^q) by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (p _ m) a)
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have a : F z = g z :=
    (restrict_coe F T ⟨z,hz⟩).symm.trans
      ((congrArg (fun τ : T ≃ₐ[E] T => (τ ⟨z,hz⟩).val) eq).trans (restrict_coe g T _))
  rw [AlgEquiv.mul_apply,a]
  exact g.symm_apply_apply z

end Synchronous

open Lean in
run_cmd do
  for name in [``Synchronous.prescribe] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
