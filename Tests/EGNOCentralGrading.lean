/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:28:46 +08:00
-/
import CatLib.FusionCategory.Grading.CentralGrading

open CategoryTheory CatLib
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

universe u

example {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (F : FDRep k G ⥤ Center C)
    [F.Braided] [F.Linear k] [F.Additive] [F.Full] [F.Faithful]
    (sums : ∀ V, IsSumOfTensorUnits (F.obj V).1) :
    ∃ γ : FusionGrading k C G, Function.Surjective γ.degree :=
  CentralFiber.exists_grading F sums

#print axioms CentralFiber.braided
#print axioms CentralFiber.exists_frame
#print axioms CentralFiber.whiskerEquiv
#print axioms CentralFiber.operator_monoidal
#print axioms CentralFiber.degree_apply
#print axioms CentralFiber.degree_mul
#print axioms CentralFiber.fixed_vector
#print axioms CentralFiber.faithful
#print axioms CentralFiber.exists_grading
