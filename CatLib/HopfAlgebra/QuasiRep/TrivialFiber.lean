/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:06:31 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.GlobalDimension
public import CatLib.TensorCategory.Reconstruction.FiniteFiberFunctor

/-! # Forgetting the action of a quasi-bialgebra with trivial associator -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u
variable {k H : Type u} [Field k] [Ring H] [Algebra k H]
    (Q : QuasiBialgebra k H) (e : Q.associator = 1)

include e in
theorem forget_associator (X Y Z : FiniteModuleRep k H) :
    (Q.associatorIso X Y Z).hom.hom = (α_ X.V Y.V Z.V).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
  refine (Q.associatorIso_hom_apply X Y Z x y z).trans ?_
  rw [e,Units.val_one]
  simp only [Algebra.TensorProduct.one_def,TensorProduct.map_tmul,eval_apply,map_one]
  rfl

/-- The forgetful functor is monoidal with identity comparisons. -/
@[instance_reducible] def plainMonoidal :
    letI := Q.monoidalCategory
    (forget k H).Monoidal := by
  letI := Q.monoidalCategory
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun _ _ => by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id];rfl
    μIso_hom_natural_right := fun _ _ => by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id];rfl
    associativity := fun X Y Z => by
      simp only [Iso.refl_hom,id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
      exact Q.forget_associator e X Y Z
    left_unitality := fun X => (Q.quasiFiberStructure_isNormalized.1 X).symm
    right_unitality := fun X => (Q.quasiFiberStructure_isNormalized.2 X).symm }

def standardFiber :
    letI := Q.monoidalCategory
    FiniteFiberFunctor k (FiniteModuleRep k H) := by
  let := Q.monoidalCategory
  let := Q.plainMonoidal e
  exact (show FiberFunctor k (FiniteModuleRep k H) from
    ⟨forget k H, Q.quasiFiberStructure.base⟩).toFinite

end CatLib.QuasiBialgebra
