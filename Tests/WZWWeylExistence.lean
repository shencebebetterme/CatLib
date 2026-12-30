/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:30:40 +08:00
-/
import CatLib.Modular.WZW.WeylExistence

open CatLib CategoryTheory CatLib.WZW DynkinType QuantumGroup.Lusztig

noncomputable section
variable (t : DynkinType) (k : ℕ) (a : Fin t.rank → ℕ)

example : IsWeylModule (t.weylModule 0 a) := t.isWeylModule_weylModule 0 a

example : Indecomposable (t.weylModule k a) :=
  (t.isWeylModule_weylModule k a).indecomposable

example (X : t.TypeOneModules k) (x : X.obj.obj.V) (hx : GradedHighest a X.obj x) :
    ∃! f : t.weylModule k a ⟶ X, f.hom.val.hom.hom (t.weylGenerator k a) = x :=
  t.weylModule_universal k a X x hx

example (b : Weight t k) : Nonempty (t.weylModule k b.val ≅ b.integrableModule) :=
  weylModule_iso_integrable b

example (ha : t.level a ≤ k) : HasBothWeylFiltrations (t.weylModule k a) :=
  ((t.weylModule_levelBound_iff k a).mpr ha).bothFiltrations

#print axioms quantumDatum_isFiniteType
#print axioms typeOne_cyclic_dimension_bound
#print axioms exists_weyl
#print axioms IsWeylModule.indecomposable
#print axioms weylModule_levelBound_iff
#print axioms weylModule_iso_integrable
