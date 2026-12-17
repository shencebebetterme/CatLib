/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import CatLib.LieTheory.Weights
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Weights, characters and the universal highest weight module -/

@[expose] public section

namespace CatLib.LieTheory

section Weights

variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- A highest weight generator `v` of weight `μ` for a Cartan subalgebra `H`
is nonzero, is killed by the positive subalgebra `N`, and generates all of `V`. -/
structure IsHighestWeightGenerator (H N : LieSubalgebra K L) (μ : Module.Dual K H)
    (v : V) : Prop where
  ne_zero : v ≠ 0
  weight : v ∈ LieModule.weightSpace V (μ : H → K)
  singular : ∀ x : N, ⁅(x : L), v⁆ = 0
  cyclic : LieSubmodule.lieSpan K L {v} = ⊤

/-- For simple-root subalgebras `S i`, integrability means that the string of
vectors obtained by acting on any `v` with any one `S i` spans a finite-dimensional space. -/
def IsIntegrableFor {ι : Type*} (S : ι → LieSubalgebra K L) (V : Type*)
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] : Prop :=
  ∀ (v : V) (i : ι), FiniteDimensional K (LieSubmodule.lieSpan K (S i) {v})

end Weights

section Character

variable {K H : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
variable (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule H V] [LieModule K H V]
  [FiniteDimensional K V]

/-- For weights in an additive lattice `P` with evaluation `ev` on `H`, the coefficient
of `μ` in the integral formal character of `V` is the dimension of its simultaneous eigenspace.
Injectivity `hinj` ensures the finite set of occurring weights has finite preimage. -/
noncomputable def formalCharacter {P : Type*} [AddCommGroup P] (ev : P →+ (H → K))
    (hinj : Function.Injective ev) : AddMonoidAlgebra ℤ P :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite
    (fun μ ↦ (Module.finrank K (LieModule.weightSpace V (ev μ)) : ℤ)) (by
      apply ((LieModule.finite_genWeightSpace_ne_bot K H V).preimage hinj.injOn).subset
      intro μ hμ
      change LieModule.genWeightSpace V (ev μ) ≠ ⊥
      intro hzero
      have hspace : LieModule.weightSpace V (ev μ) = ⊥ :=
        le_bot_iff.mp (hzero ▸ LieModule.weightSpace_le_genWeightSpace (M := V) (ev μ))
      apply hμ
      change (Module.finrank K (LieModule.weightSpace V (ev μ)) : ℤ) = 0
      rw [hspace]
      have : Subsingleton (⊥ : LieSubmodule K H V) := ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero])

/-- Reading the `μ` coefficient of the character recovers its weight multiplicity in `V`, as an integer. -/
theorem formalCharacter_coeff {P : Type*} [AddCommGroup P] (ev : P →+ (H → K))
    (hinj : Function.Injective ev) (μ : P) :
    (formalCharacter V ev hinj).coeff μ = (Module.finrank K (LieModule.weightSpace V (ev μ)) : ℤ) :=
  rfl

end Character

section Verma

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable (H N : LieSubalgebra K L) (μ : Module.Dual K H)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => UniversalEnvelopingAlgebra.ι K (L := L)

/-- The left ideal of relations on the highest vector of weight `μ`: elements of
the positive subalgebra `N` kill it, and each `h : H` acts by `μ h`. -/
def vermaRelations : Submodule U U :=
  Submodule.span U (Set.range (fun x : N ↦ ι (x : L)) ∪
    Set.range (fun h : H ↦ ι (h : L) - algebraMap K U (μ h)))

/-- Kirillov's `Mμ` is the left regular module of the enveloping algebra modulo
the relations for the Cartan subalgebra `H` and positive subalgebra `N`. -/
abbrev VermaModule := U ⧸ vermaRelations H N μ

/-- In a left `U`-module `V`, a vector `v` satisfying the positive-root and Cartan
relations defines a map from the Verma module. It sends the class of `u` to `u • v`. -/
def vermaLift {V : Type*} [AddCommGroup V] [Module U V] (v : V)
    (hN : ∀ x : N, ι (x : L) • v = 0)
    (hH : ∀ h : H, ι (h : L) • v = algebraMap K U (μ h) • v) :
    VermaModule H N μ →ₗ[U] V := by
  let act : U →ₗ[U] V :=
    { toFun := (· • v), map_add' := fun a b ↦ add_smul a b v,
      map_smul' := fun a b ↦ mul_smul a b v }
  apply (vermaRelations H N μ).liftQ act
  apply Submodule.span_le.mpr
  rintro _ (⟨x, rfl⟩ | ⟨h, rfl⟩)
  · exact hN x
  · change (ι (h : L) - algebraMap K U (μ h)) • v = 0
    rw [sub_smul, hH h, sub_self]

/-- A map out of the Verma module is fixed by the image of its highest vector, the
class of 1. The positive-root and Cartan relations determine which images are allowed. -/
theorem vermaLift_unique {V : Type*} [AddCommGroup V] [Module U V] (v : V)
    (hN : ∀ x : N, ι (x : L) • v = 0)
    (hH : ∀ h : H, ι (h : L) • v = algebraMap K U (μ h) • v)
    (F : VermaModule H N μ →ₗ[U] V) (hF : F (Submodule.Quotient.mk (1 : U)) = v) :
    F = vermaLift H N μ v hN hH := by
  apply (vermaRelations H N μ).quot_hom_ext
  intro u
  calc
    F (Submodule.Quotient.mk u) = F (u • Submodule.Quotient.mk (1 : U)) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    _ = u • v := by rw [F.map_smul, hF]
    _ = vermaLift H N μ v hN hH (Submodule.Quotient.mk u) := rfl

/-- If `v` generates `V` under the enveloping algebra, the induced map onto `V`
is surjective. Each witness `u` for cyclicity gives the preimage represented by `u`. -/
theorem vermaLift_surjective {V : Type*} [AddCommGroup V] [Module U V] (v : V)
    (hN : ∀ x : N, ι (x : L) • v = 0)
    (hH : ∀ h : H, ι (h : L) • v = algebraMap K U (μ h) • v)
    (cyclic : ∀ w : V, ∃ u : U, u • v = w) :
    Function.Surjective (vermaLift H N μ v hN hH) := by
  intro w
  obtain ⟨u, hu⟩ := cyclic w
  exact ⟨Submodule.Quotient.mk u, hu⟩

/-- For a highest weight module generated by `v`, quotienting the Verma module by
the annihilating submodule gives a linear equivalence over the enveloping algebra. -/
noncomputable def vermaQuotientEquiv {V : Type*} [AddCommGroup V] [Module U V] (v : V)
    (hN : ∀ x : N, ι (x : L) • v = 0)
    (hH : ∀ h : H, ι (h : L) • v = algebraMap K U (μ h) • v)
    (cyclic : ∀ w : V, ∃ u : U, u • v = w) :
    (VermaModule H N μ ⧸ LinearMap.ker (vermaLift H N μ v hN hH)) ≃ₗ[U] V :=
  LinearMap.quotKerEquivOfSurjective _ (vermaLift_surjective H N μ v hN hH cyclic)

end Verma

/-- The shifted action in (8.20) translates a weight `μ` by `ρ`, applies `w`,
and then translates back. -/
def shiftedWeight {W P : Type*} [AddCommGroup P] [SMul W P] (ρ : P) (w : W) (μ : P) : P :=
  w • (μ + ρ) - ρ

/-- The shifts cancel when composing two Weyl group elements `u` and `w`. -/
theorem shiftedWeight_mul {W P : Type*} [Monoid W] [AddCommGroup P] [MulAction W P]
    (ρ : P) (u w : W) (μ : P) :
    shiftedWeight ρ (u * w) μ = shiftedWeight ρ u (shiftedWeight ρ w μ) := by
  simp [shiftedWeight, mul_smul]

end CatLib.LieTheory
