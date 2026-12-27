/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lie/HighestWeightCharacter/Simple.
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.Induced
public import CatLib.LieTheory.HighestWeight.VermaNonzero
public import CatLib.LieTheory.HighestWeight.DominantWeights

@[expose] public section

/-
The simple highest weight module of a linear form on the Cartan subalgebra.
-/

/-!
# The simple module of a highest weight

For a linear form `μ` the module `L(μ)` is simple with a highest weight vector of weight `μ`,
and it is, up to isomorphism, the only simple module with such a vector.

## Main statements

* `LieAlgebra.IsKilling.isSimpleModule_simpleHighestWeightModule`: `L(λ)` is simple.
* `LieAlgebra.IsKilling.exists_highest_simpleHighestWeightModule`: its highest weight vector.
* `LieAlgebra.IsKilling.nonempty_linearEquiv_of_highest`: uniqueness.
* `LieAlgebra.IsKilling.finiteDimensional_simpleHighestWeightModule`: finite dimension for dominant
  integral weights.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The module `L(λ)` is simple. -/
theorem isSimpleModule_simpleHighestWeightModule (l : Dual K H) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (SimpleHighestWeightModule H b l) := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨vermaRadical_ne_top H b l, fun P hP => ?_⟩
  by_contra hPtop
  exact lt_irrefl _ (lt_of_lt_of_le hP (le_sSup hPtop))

/-- The module `L(μ)` has a highest weight vector of weight `μ`. -/
theorem exists_highest_simpleHighestWeightModule (μ : Dual K H) :
    ∃ g : SimpleHighestWeightModule H b μ, g ≠ 0 ∧
      (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0) ∧
      ∀ h : H, ι K (h : L) • g = μ h • g := by
  set one : rootVermaModule H b μ := Submodule.Quotient.mk 1
  refine ⟨Submodule.Quotient.mk one, fun h0 => ?_, fun α hα x hx => ?_, fun h => ?_⟩
  · refine vermaRadical_ne_top H b μ (eq_top_iff.2 fun m _ => ?_)
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have h1 := Submodule.smul_mem _ u ((Submodule.Quotient.mk_eq_zero _).1 h0)
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h1
  · have h1 : ι K x • one = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Or.inl
        ⟨⟨x, LieSubalgebra.subset_lieSpan ⟨α, hα, hx⟩⟩, rfl⟩)
    rw [← Submodule.Quotient.mk_smul, h1, Submodule.Quotient.mk_zero]
  · have h1 : ι K (h : L) • one =
        algebraMap K (UniversalEnvelopingAlgebra K L) (μ h) • one := by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, Submodule.Quotient.eq]
      exact Submodule.subset_span (Or.inr ⟨h, rfl⟩)
    refine ((Submodule.Quotient.mk_smul _ _ _).symm.trans
      (congrArg Submodule.Quotient.mk h1)).trans ?_
    rw [Submodule.Quotient.mk_smul, algebraMap_smul]

/-- A simple module with a highest weight vector of weight `μ` is isomorphic to `L(μ)`. -/
theorem nonempty_linearEquiv_of_highest {V : Type*} [AddCommGroup V] [Module K V]
    [Module (UniversalEnvelopingAlgebra K L) V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]
    [IsSimpleModule (UniversalEnvelopingAlgebra K L) V] {v : V} {μ : Dual K H} (hv : v ≠ 0)
    (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • v = 0)
    (hh : ∀ h : H, ι K (h : L) • v = μ h • v) :
    Nonempty (SimpleHighestWeightModule H b μ ≃ₗ[UniversalEnvelopingAlgebra K L]
      V) := by
  let f : rootVermaModule H b μ →ₗ[UniversalEnvelopingAlgebra K L] V :=
    CatLib.LieTheory.vermaLift H _ μ v (positive_annihilates H b hn) (fun h => by
      rw [algebraMap_smul, hh])
  have hsurj : Function.Surjective f := fun w => by
    obtain ⟨u, hu⟩ := IsSimpleModule.toSpanSingleton_surjective
      (UniversalEnvelopingAlgebra K L) hv w
    exact ⟨Submodule.Quotient.mk u, hu⟩
  let e := f.quotKerEquivOfSurjective hsurj
  have hco : IsCoatom (LinearMap.ker f) :=
    isSimpleModule_iff_isCoatom.1 (IsSimpleModule.congr e)
  have hle : LinearMap.ker f ≤ vermaRadical H b μ := le_sSup hco.1
  have heq : LinearMap.ker f = vermaRadical H b μ := by
    by_contra hne
    exact vermaRadical_ne_top H b _ (hco.2 _ (lt_of_le_of_ne hle hne))
  exact ⟨(Submodule.quotEquivOfEq _ _ heq.symm).trans e⟩

variable {b} in
/-- For a dominant integral weight `μ` the module `L(μ)` is finite dimensional. -/
theorem finiteDimensional_simpleHighestWeightModule {μ : Dual K H} (hμ : IsDominantWeight H b μ) :
    FiniteDimensional K (SimpleHighestWeightModule H b μ) := by
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_simpleHighestWeightModule H b μ
  have := isSimpleModule_simpleHighestWeightModule H b μ
  exact finiteDimensional_of_isSimpleModule hg hn hh hμ

open scoped Classical in
/-- The character of the simple module of highest weight μ, extended by zero for
infinite-dimensional modules so that sums can be indexed by the entire group of weights. -/
def highestWeightCharacter (μ : Dual K H) : AddMonoidAlgebra ℤ (Dual K H) :=
  if _h : FiniteDimensional K (SimpleHighestWeightModule H b μ) then
    formalCharacter H (SimpleHighestWeightModule H b μ)
  else 0

end LieAlgebra.IsKilling
end
