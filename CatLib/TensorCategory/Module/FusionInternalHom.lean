module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Module.InternalEnd

/-! # Computing internal Homs by their simple summands

For a left module category over a multifusion category, the representing
property of EGNO, *Tensor Categories*, §7.9, computes the multiplicity of
`s` in `[m,n]` from the space of maps `s ⊙ₗ m ⟶ n`. Over an arbitrary
field each copy contributes `dim End(s)`. In a split category this is one.
-/

@[expose] public section
noncomputable section

namespace CatLib.ModuleInternalHom

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

/-- The internal Hom bijection is linear whenever the action at `m` is additive and linear. -/
def actingHomLinearEquiv {m n : M} {H : C} (h : ModuleInternalHom C m n H)
    [(actionRight C m).Additive] [(actionRight C m).Linear k] (X : C) :
    (X ⟶ H) ≃ₗ[k] (X ⊙ₗ m ⟶ n) := by
  let ev := FiniteRightAdjoint.evaluate k (actionRight C m) h.eval X
  have eq : ⇑ev = ⇑(actingHomEquiv h X) := funext fun f => (h.homEquiv_eq f).symm
  exact LinearEquiv.ofBijective ev (by rw [eq]; exact (actingHomEquiv h X).bijective)

/-- Number of copies of a simple class in the internal Hom over an arbitrary field. -/
def simpleMultiplicity (m n : M) (s : SimpleClass C) : ℕ :=
  Module.finrank k (s.rep ⊙ₗ m ⟶ n) / Module.finrank k (s.rep ⟶ s.rep)

/-- In a split category the multiplicity is the ordinary dimension of the action Hom space. -/
theorem simpleMultiplicity_of_split (split : IsSplit k C) (m n : M) (s : SimpleClass C) :
    simpleMultiplicity k m n s = Module.finrank k (s.rep ⊙ₗ m ⟶ n) := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (End s.rep)) (split s.rep)
  simp [simpleMultiplicity, ← (End.linearEquiv (R := k) (X := s.rep)).finrank_eq,
    ← e.toLinearEquiv.finrank_eq]

attribute [local instance] FiniteAbelianCategory.finite_simples

/-- The candidate internal Hom as a finite biproduct of simple representatives. -/
abbrev fusionObject [FiniteAbelianCategory k C] (m n : M) : C :=
  SimpleClass.biproduct (simpleMultiplicity (C := C) k m n)

variable [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C]
  [LinearModuleCategory C M k]

/-- The division defining the multiplicity is exact for every simple class. -/
theorem simpleMultiplicity_mul_end_finrank (m n : M) (s : SimpleClass C) :
    simpleMultiplicity k m n s * Module.finrank k (s.rep ⟶ s.rep) =
      Module.finrank k (s.rep ⊙ₗ m ⟶ n) := by
  obtain ⟨H, ⟨h⟩⟩ := exists_rep (C := C) k m n
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  apply Nat.div_mul_cancel
  rw [← (actingHomLinearEquiv k h s.rep).finrank_eq]
  exact (IsMultifusionCategory.semisimple (k := k) H).end_finrank_dvd k s

/-- To identify a proposed sum as the internal Hom, it suffices to compute
the dimensions of the action Hom spaces on the simple representatives. -/
def ofSimpleMultiplicities (m n : M) (μ : SimpleClass C → ℕ)
    (dim : ∀ s, μ s * Module.finrank k (s.rep ⟶ s.rep) = Module.finrank k (s.rep ⊙ₗ m ⟶ n)) :
    ModuleInternalHom C m n (SimpleClass.biproduct μ) := by
  apply Classical.choice
  obtain ⟨H, ⟨h⟩⟩ := exists_rep (C := C) k m n
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨h.ofIsoObj ?_⟩
  exact ((IsMultifusionCategory.semisimple (k := k) H).isoSimpleBiproduct k μ
    (fun s => (actingHomLinearEquiv k h s.rep).finrank_eq.trans (dim s).symm)).symm

/-- The biproduct with the computed multiplicities represents the internal Hom functor. -/
def fusionWitness (m n : M) : ModuleInternalHom C m n (fusionObject (C := C) k m n) :=
  ofSimpleMultiplicities k m n (simpleMultiplicity k m n) (simpleMultiplicity_mul_end_finrank k m n)

/-- The representing isomorphism from any internal Hom to the computed biproduct. -/
def isoFusionObject {m n : M} {H : C} (h : ModuleInternalHom C m n H) :
    H ≅ fusionObject (C := C) k m n := h.uniqueUpToIso (fusionWitness k m n)

/-- In a split multifusion category, take one copy of each simple for each
dimension of its action Hom space. Algebraic closure supplies `split_of_isAlgClosed`. -/
def fusionWitnessOfSplit (split : IsSplit k C) (m n : M) :
    ModuleInternalHom C m n (SimpleClass.biproduct fun s : SimpleClass C =>
      Module.finrank k (s.rep ⊙ₗ m ⟶ n)) := by
  have mult : simpleMultiplicity (C := C) k m n =
      fun s : SimpleClass C => Module.finrank k (s.rep ⊙ₗ m ⟶ n) :=
    funext (simpleMultiplicity_of_split k split m n)
  simpa only [fusionObject, mult] using (fusionWitness (C := C) k m n)

/-- The internal End algebra with the explicit biproduct as its carrier. -/
def fusionEnd (m : M) : Mon C := endAlgebra (fusionWitness (C := C) k m m)

end CatLib.ModuleInternalHom
