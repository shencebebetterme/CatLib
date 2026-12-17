/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:41:16 +08:00
-/
import CatLib.HopfAlgebra.YetterDrinfeld.ActionTensor
import CatLib.HopfAlgebra.Coopposite

/-! The reconstructed actions, including the corrected left-comodule convention. -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.FiniteRightComodule CatLib.YetterDrinfeld
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

example (h : H) (r : k) :
    unitEquiv k H (action k H (𝟙_ (Center (FiniteRightComodule k H))) h
      ((unitEquiv k H).symm r)) = Coalgebra.counit (R := k) h * r :=
  action_unit k H h r

example (Z W : Center (FiniteRightComodule k H)) (h : H) (z : Z.1.obj) (w : W.1.obj) :
    tensorEquiv Z.1 W.1 (action k H (Z ⊗ W) h ((tensorEquiv Z.1 W.1).symm (z ⊗ₜ[k] w))) =
      TensorProduct.map ((action k H Z).toLinearMap.flip z) ((action k H W).toLinearMap.flip w)
        (TensorProduct.comm k H H (Coalgebra.comul h)) :=
  action_tensor k H Z W h z w

/-- For left comodules this is the ordinary diagonal action, as on p. 166 of the errata. -/
example (Z W : Center (FiniteRightComodule k (Coopposite H))) (h : H) (z : Z.1.obj) (w : W.1.obj) :
    tensorEquiv Z.1 W.1 (action k (Coopposite H) (Z ⊗ W) (Coopposite.of h)
      ((tensorEquiv Z.1 W.1).symm (z ⊗ₜ[k] w))) =
      TensorProduct.map
        (((action k (Coopposite H) Z).toLinearMap.flip z) ∘ₗ (Coopposite.equiv k H).symm.toLinearMap)
        (((action k (Coopposite H) W).toLinearMap.flip w) ∘ₗ (Coopposite.equiv k H).symm.toLinearMap)
        (Coalgebra.comul h) := by
  rw [action_tensor]
  have e : TensorProduct.comm k (Coopposite H) (Coopposite H)
      (Coalgebra.comul (R := k) (Coopposite.of h)) =
      TensorProduct.map (Coopposite.equiv k H).symm.toLinearMap (Coopposite.equiv k H).symm.toLinearMap
        (Coalgebra.comul h) := by
    change TensorProduct.comm k H H (TensorProduct.comm k H H (Coalgebra.comul h)) =
      TensorProduct.map (LinearMap.id : H →ₗ[k] H) LinearMap.id (Coalgebra.comul h)
    simp
  rw [e, TensorProduct.map_map]

#print axioms CatLib.YetterDrinfeld.gamma_center_unit
#print axioms CatLib.YetterDrinfeld.action_unit
#print axioms CatLib.YetterDrinfeld.action_tensor
