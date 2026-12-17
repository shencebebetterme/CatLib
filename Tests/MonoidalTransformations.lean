/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 04:02:22 +08:00
-/
import CatLib.FusionCategory.Finiteness.Transformations

/-! # Comparing two fixed tensor functors -/

open CategoryTheory CatLib
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (F G : C ⥤ D) [F.Additive] [G.Additive]
    [F.Linear k] [G.Linear k] [F.Monoidal] [G.Monoidal]

example : Finite {e : F ≅ G // e.hom.IsMonoidal} := by
  let := finite_monoidalTransformations k F G
  let f : {e : F ≅ G // e.hom.IsMonoidal} → {a : F ⟶ G // a.IsMonoidal} :=
    fun e => ⟨e.val.hom,e.property⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (Iso.ext (congrArg (fun a : {a : F ⟶ G // a.IsMonoidal} => a.val) h))

example [Fintype (SimpleClass C)] :
    Nat.card {a : F ⟶ G // a.IsMonoidal} ≤
      ∑ i : SimpleClass C, Module.finrank k (F.obj i.rep ⟶ G.obj i.rep) :=
  card_monoidalTransformations_le k F G

#print axioms IsFiniteSemisimple.simple_map_retract
#print axioms linearIndependent_of_separating_multipliers
#print axioms faithful_tensorLeft_of_nonzero
#print axioms exists_separating_simple
#print axioms monoidal_relation_mul
#print axioms linearIndependent_monoidalTransformations
#print axioms finite_monoidalTransformations
#print axioms card_monoidalTransformations_le
