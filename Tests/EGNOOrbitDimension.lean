/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:57:23 +08:00
-/
import CatLib.TensorCategory.Equivariantization.OrbitDimension

/-! EGNO 4.15.8–9. In particular no invertibility condition on the group order is used. -/

open CatLib CategoryTheory Limits
open CatLib.CategoricalGroupAction CatLib.EquivariantObject CatLib.GrothendieckRing

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

section Orbit
variable [HasZeroMorphisms C] (X : C) [Simple X]

example (g : G) :
    g ∈ simpleStabilizer G X ↔ Nonempty ((act C g).obj X ≅ X) :=
  mem_simpleStabilizer_iff G X g

example (i : SimpleClass C) :
    i ∈ simpleOrbit G X ↔ ∃ g : G, Nonempty (i.rep ≅ (act C g).obj X) :=
  mem_simpleOrbit_iff G X i

example : (simpleOrbit G X).ncard = (simpleStabilizer G X).index :=
  simpleOrbit_ncard G X

end Orbit

attribute [local instance] EquivariantObject.isTensorCategory Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [Finite G] [Abelian C] [Linear k C]
    {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]

example [LocallyFinite k C] [∀ g : G, (act C g).Linear k] {n : ℕ} (v : Fin n → SimpleClass C)
    (e : Y.obj ≅ ⨁ fun j => (v j).rep) {f : X ⟶ Y.obj} (hf : f ≠ 0) :
    n * Module.finrank k (X ⟶ X) =
      Module.finrank k (X ⟶ Y.obj) * (simpleStabilizer G X).index :=
  card_decomposition_mul_finrank_end k (Y := Y) v e hf

variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] [TensorGroupAction k G C] [Fintype (SimpleClass C)]

example {f : X ⟶ Y.obj} (hf : f ≠ 0) :
    letI := finiteSimpleClasses k G C
    letI := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
    (compositionPositiveBasis k).fpDim (of Y) * Module.finrank k (X ⟶ X) =
      (Module.finrank k (X ⟶ Y.obj) : ℝ) * (simpleStabilizer G X).index *
        (compositionPositiveBasis k).fpDim (of X) :=
  compositionFPDim_simple_mul_finrank_end k (Y := Y) hf

example [IsAlgClosed k] (f : X ⟶ Y.obj) [Mono f] :
    letI := finiteSimpleClasses k G C
    letI := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
    (compositionPositiveBasis k).fpDim (of Y) =
      (Module.finrank k (X ⟶ Y.obj) : ℝ) * (simpleStabilizer G X).index *
        (compositionPositiveBasis k).fpDim (of X) :=
  compositionFPDim_simple k (Y := Y) (f := f)
    (fun h => Simple.not_isZero X (IsZero.of_mono_eq_zero f h))

#print axioms simpleAction
#print axioms mem_simpleStabilizer_iff
#print axioms mem_simpleOrbit_iff
#print axioms simpleOrbit_ncard
#print axioms mem_simpleOrbit_of_decomposition
#print axioms card_fiber_mul_finrank_end
#print axioms card_decomposition_mul_finrank_end
#print axioms compositionFPDim_obj_of_decomposition
#print axioms compositionFPDim_simple_mul_finrank_end
#print axioms compositionFPDim_simple
