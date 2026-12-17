/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 23:03:55 +08:00
-/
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

/-- If `H` represents `[m,n]` and the action at `m` is additive and linear, the bijection
`Hom_C(X,H) ≃ₗ[k] Hom_M(X ⊙ₗ m,n)` sends `f` to `ev ∘ (f ⊵ₗ m)`. -/
def actingHomLinearEquiv {m n : M} {H : C} (h : ModuleInternalHom C m n H)
    [(actionRight C m).Additive] [(actionRight C m).Linear k] (X : C) :
    (X ⟶ H) ≃ₗ[k] (X ⊙ₗ m ⟶ n) := by
  let ev := FiniteRightAdjoint.evaluate k (actionRight C m) h.eval X
  have eq : ⇑ev = ⇑(actingHomEquiv h X) := funext fun f => (h.homEquiv_eq f).symm
  exact LinearEquiv.ofBijective ev (by rw [eq]; exact (actingHomEquiv h X).bijective)

/-- The multiplicity of a simple representative `S` in a multifusion internal Hom is
`r(S) = dimₖ Hom_M(S ⊙ₗ m,n) / dimₖ End_C(S)`. Each copy of `S` contributes
one copy of `End_C(S)` to `Hom_C(S,[m,n])`. -/
def simpleMultiplicity (m n : M) (s : SimpleClass C) : ℕ :=
  Module.finrank k (s.rep ⊙ₗ m ⟶ n) / Module.finrank k (s.rep ⟶ s.rep)

/-- In a split category `End_C(S) ≅ k`, so `r(S) = dimₖ Hom_M(S ⊙ₗ m,n)`. -/
theorem simpleMultiplicity_of_split (split : IsSplit k C) (m n : M) (s : SimpleClass C) :
    simpleMultiplicity k m n s = Module.finrank k (s.rep ⊙ₗ m ⟶ n) := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (End s.rep)) (split s.rep)
  simp [simpleMultiplicity, ← (End.linearEquiv (R := k) (X := s.rep)).finrank_eq,
    ← e.toLinearEquiv.finrank_eq]

attribute [local instance] FiniteAbelianCategory.finite_simples

/-- The candidate internal Hom `B = ⨁ (s : Irr(C)) (i : Fin (r s)), s.rep` contains
`r s = simpleMultiplicity k m n s` copies of each simple representative `s.rep`. -/
abbrev fusionObject [FiniteAbelianCategory k C] (m n : M) : C :=
  SimpleClass.biproduct (simpleMultiplicity (C := C) k m n)

variable [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C]
  [LinearModuleCategory C M k]

/-- For each simple `S`, the equality `r(S) · dimₖ End_C(S) = dimₖ Hom_M(S ⊙ₗ m,n)`
shows that the quotient defining its multiplicity is exact. -/
theorem simpleMultiplicity_mul_end_finrank (m n : M) (s : SimpleClass C) :
    simpleMultiplicity k m n s * Module.finrank k (s.rep ⟶ s.rep) =
      Module.finrank k (s.rep ⊙ₗ m ⟶ n) := by
  obtain ⟨H, ⟨h⟩⟩ := exists_rep (C := C) k m n
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  apply Nat.div_mul_cancel
  rw [← (actingHomLinearEquiv k h s.rep).finrank_eq]
  exact (IsMultifusionCategory.semisimple (k := k) H).end_finrank_dvd k s

/-- The sum `⨁ (s : Irr(C)) (i : Fin (μ s)), s.rep` represents `[m,n]` whenever
`μ s · dimₖ End_C(S) = dimₖ Hom_M(S ⊙ₗ m, n)` for each representative `S = s.rep`. -/
def ofSimpleMultiplicities (m n : M) (μ : SimpleClass C → ℕ)
    (dim : ∀ s, μ s * Module.finrank k (s.rep ⟶ s.rep) = Module.finrank k (s.rep ⊙ₗ m ⟶ n)) :
    ModuleInternalHom C m n (SimpleClass.biproduct μ) := by
  apply Classical.choice
  obtain ⟨H, ⟨h⟩⟩ := exists_rep (C := C) k m n
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨h.ofIsoObj ?_⟩
  exact ((IsMultifusionCategory.semisimple (k := k) H).isoSimpleBiproduct k μ
    (fun s => (actingHomLinearEquiv k h s.rep).finrank_eq.trans (dim s).symm)).symm

/-- For the biproduct `B = fusionObject k m n`, the bijection
`Hom_C(X,B) ≃ Hom_M(X ⊙ₗ m,n)` is natural in the acting object `X`. -/
def fusionWitness (m n : M) : ModuleInternalHom C m n (fusionObject (C := C) k m n) :=
  ofSimpleMultiplicities k m n (simpleMultiplicity k m n) (simpleMultiplicity_mul_end_finrank k m n)

/-- If `H` represents `[m,n]`, uniqueness of representing objects gives
`H ≅ ⨁ (s : Irr(C)) (i : Fin (r s)), s.rep`, where `r s` is the computed multiplicity. -/
def isoFusionObject {m n : M} {H : C} (h : ModuleInternalHom C m n H) :
    H ≅ fusionObject (C := C) k m n := h.uniqueUpToIso (fusionWitness k m n)

/-- In a split multifusion category, `[m,n] ≅ ⨁ (s : Irr(C)) (i : Fin (r s)), s.rep`
with `r s = dimₖ Hom_M(s.rep ⊙ₗ m, n)`. Here `⊙ₗ` denotes the module action.
Over an algebraically closed field, `split_of_isAlgClosed` supplies the split hypothesis. -/
def fusionWitnessOfSplit (split : IsSplit k C) (m n : M) :
    ModuleInternalHom C m n (SimpleClass.biproduct fun s : SimpleClass C =>
      Module.finrank k (s.rep ⊙ₗ m ⟶ n)) := by
  have mult : simpleMultiplicity (C := C) k m n =
      fun s : SimpleClass C => Module.finrank k (s.rep ⊙ₗ m ⟶ n) :=
    funext (simpleMultiplicity_of_split k split m n)
  simpa only [fusionObject, mult] using (fusionWitness (C := C) k m n)

/-- The internal End algebra has carrier `[m,m] = fusionObject k m m` and
multiplication `[m,m] ⊗ [m,m] ⟶ [m,m]` given by internal composition. -/
def fusionEnd (m : M) : Mon C := endAlgebra (fusionWitness (C := C) k m m)

end CatLib.ModuleInternalHom
