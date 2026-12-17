/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:27:55 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal

/-! EGNO 5.2.3. The algebra and representation spaces have independent
universes. Neither finiteness of the algebra nor an antipode is assumed. -/

open CategoryTheory MonoidalCategory CatLib Coalgebra
open scoped TensorProduct
open CatLib.FiniteModuleRep

universe u v
variable {k : Type u} {A : Type v} [Field k] [Ring A]

section Algebra
variable [Algebra k A] (X Y : FiniteModuleRep k A)

example : Linear k (FiniteModuleRep k A) := inferInstance
example : FiniteDimensional k (X ⟶ Y) := inferInstance
example : (FiniteModuleRep.forget k A).Faithful := inferInstance
example : (FiniteModuleRep.forget k A).Linear k := inferInstance

example (f : X ⟶ Y) (a : A) (x : X.V) :
    f.hom.hom (X.ρ a x) = Y.ρ a (f.hom.hom x) := f.comm a x

example (p : X.V ≅ Y.V)
    (h : ∀ (a : A) (x : X.V), p.hom.hom (X.ρ a x) = Y.ρ a (p.hom.hom x)) : X ≅ Y :=
  isoMk p h

example (a b : A) (x : X.V) (y : Y.V) :
    X.tensorAction Y (a ⊗ₜ[k] b) (x ⊗ₜ[k] y) = X.ρ a x ⊗ₜ[k] Y.ρ b y := by
  rw [tensorAction_tmul, TensorProduct.map_tmul]

end Algebra

section Bialgebra
variable [Bialgebra k A] (X Y : FiniteModuleRep k A)

example : MonoidalCategory (FiniteModuleRep k A) := inferInstance
example : MonoidalPreadditive (FiniteModuleRep k A) := inferInstance
example : MonoidalLinear k (FiniteModuleRep k A) := inferInstance
example : (FiniteModuleRep.forget k A).Monoidal := inferInstance

example (a : A) (x : X.V) (y : Y.V) :
    (X ⊗ Y).ρ a (x ⊗ₜ[k] y) =
      TensorProduct.map (X.eval x) (Y.eval y) (comul (R := k) a) :=
  tensor_ρ_apply_tmul X Y a x y

example (a : A) (r : k) : (𝟙_ (FiniteModuleRep k A)).ρ a r = counit (R := k) a * r :=
  unit_ρ_apply a r

example {Z W : FiniteModuleRep k A} (f : X ⟶ Z) (g : Y ⟶ W) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

example : Functor.LaxMonoidal.μ (FiniteModuleRep.forget k A) X Y =
    𝟙 (X.V ⊗ Y.V : ModuleCat k) := rfl

example : Functor.LaxMonoidal.ε (FiniteModuleRep.forget k A) =
    𝟙 (𝟙_ (ModuleCat.{u} k)) := rfl

end Bialgebra

#print axioms FiniteModuleRep.isoMk
#print axioms FiniteModuleRep.homLinearEquiv
#print axioms FiniteModuleRep.tensorAction_tmul
#print axioms FiniteModuleRep.tensor_ρ_apply_tmul
#print axioms FiniteModuleRep.unit_ρ_apply
#print axioms FiniteModuleRep.tensorMap
#print axioms FiniteModuleRep.associator_comm
#print axioms FiniteModuleRep.leftUnitor_comm
#print axioms FiniteModuleRep.rightUnitor_comm
#print axioms FiniteModuleRep.inducingData
#print axioms FiniteModuleRep.instMonoidalCategory
#print axioms FiniteModuleRep.instMonoidalModuleCatForget
