/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.Equivalence.Linear.
-/
module
/-
Locally finite and finite linear abelian categories are invariant under linear equivalences.
-/
public import CatLib.TensorCategory.Equivalence.Basic.Properties
public import CatLib.TensorCategory.Equivalence.Linear

@[expose] public section
open CatLib
/-! # Linear equivalences preserve local finiteness and finiteness -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

section Linear

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- Linearly equivalent categories are locally finite together. -/
theorem isLocallyFinite_congr (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] :
    AdmitsLocallyFinite k C ↔ AdmitsLocallyFinite k D :=
  haveI : e.symm.functor.Additive := e.inverse_additive
  haveI : e.symm.functor.Linear k := Equivalence.inverseLinear (R := k) e
  ⟨fun _ => AdmitsLocallyFinite.of_equivalence k e, fun _ => AdmitsLocallyFinite.of_equivalence k e.symm⟩

end Linear

end CatLib.TensorCategory
