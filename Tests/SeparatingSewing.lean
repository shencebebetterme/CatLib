import CatLib.TQFT.SeparatingSewing

/-! # Clients of the separating and four-point sewing equivalences -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor
open scoped Classical DirectSum TensorProduct

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

example (split : IsSplit k C) (H X Y Z T : C) :
    (⨁ i : SimpleClass C, (i.rep ⟶ X ⊗ Y) ⊗[k] (T ⟶ i.rep ⊗ Z)) ≃ₗ[k]
      surfaceBlock H 0 [X, Y, Z, (Tᘁ : C)] :=
  fourPointSewing k split H X Y Z T

variable [IsAlgClosed k] [Fintype (SimpleClass C)]

example (X Y Z T : C) :
    Module.finrank k (block k C 0 [X,Y,Z,(Tᘁ : C)]) =
      ∑ i : SimpleClass C, fusionMultiplicity k X Y i.rep * fusionMultiplicity k i.rep Z T :=
  fourPoint_finrank k (handle k C) X Y Z T

variable [BraidedCategory C]

example : Module.finrank k (block k C 2 []) =
    ∑ i : SimpleClass C, Module.finrank k (block k C 1 [(i.repᘁ : C)]) *
      Module.finrank k (block k C 1 [i.rep]) :=
  separating_finrank k 1 1 ([] : List C) []

example (v : block k C 2 []) :
    let e := separatingSewing k 1 1 ([] : List C) []
    e (e.symm v) = v :=
  (separatingSewing k 1 1 ([] : List C) []).apply_symm_apply v

#print axioms seamFrontIso
#print axioms mergePrefixesIso
#print axioms mergeHandlesIso
#print axioms lastSeam
#print axioms firstSeam
#print axioms sewSeparating
#print axioms seamPair
#print axioms sewSeparating_seamPair
#print axioms sewSphere
#print axioms fourPointSewing
#print axioms fourPoint_finrank
#print axioms separatingSewing
#print axioms separating_finrank
