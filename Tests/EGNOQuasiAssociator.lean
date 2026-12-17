/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:27:06 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.Associator

/-! The associator is a unit without a monoidal or normalization assumption. -/

open CategoryTheory CatLib CatLib.FiberEnd
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

noncomputable example : (End F ⊗[k] (End F ⊗[k] End F))ˣ := quasiAssociator k F J

#check tripleEndAlgEquiv
#check quasiAssociator
#check quasiAssociator_apply
#check quasiAssociator_inv_apply
#check quasiAssociator_diagram

#print axioms tripleEndAlgEquiv
#print axioms quasiAssociator
#print axioms quasiAssociator_apply
#print axioms quasiAssociator_inv_apply
#print axioms quasiAssociator_diagram
