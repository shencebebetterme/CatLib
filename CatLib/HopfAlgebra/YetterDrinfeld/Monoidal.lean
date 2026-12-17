/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:44:58 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Equivalence
public import CatLib.HopfAlgebra.YetterDrinfeld.ActionTensor
public import CatLib.HopfAlgebra.YetterDrinfeld.LeftComodule
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # The Yetter–Drinfeld tensor equivalence (EGNO 7.15.3)

Transport along the explicit comparison supplies the associator, unitors and
coherence. The formulas below identify the resulting tensor product with the
one in the correction to page 166. It uses the ordinary coproduct of `K` on
the action and the ordinary multiplication of `K` on the coaction.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeldModule

open CategoryTheory MonoidalCategory FiniteRightComodule Coalgebra
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K] (h : HasBijectiveAntipode k K)
local notation "C" => FiniteRightComodule k (Coopposite K)
local notation "Y" => YetterDrinfeldModule k K

/-- The monoidal structure transported along the comparison with the center. -/
@[instance_reducible] def monoidalCategory : MonoidalCategory Y :=
  Monoidal.transport (equivalence k K h)

/-- The forward comparison is strong monoidal. -/
@[instance_reducible] def fromCenterMonoidal :
    letI := monoidalCategory k K h
    (fromCenter k K).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (equivalence k K h)).functor.Monoidal

/-- The explicit inverse is strong monoidal as well. -/
@[instance_reducible] def toCenterMonoidal :
    letI := monoidalCategory k K h
    (toCenter k K h).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (equivalence k K h)).inverse.Monoidal

/-- The two monoidal functors have monoidal unit and counit isomorphisms. -/
theorem equivalence_isMonoidal :
    letI := monoidalCategory k K h
    letI : (equivalence k K h).functor.Monoidal := fromCenterMonoidal k K h
    letI : (equivalence k K h).inverse.Monoidal := toCenterMonoidal k K h
    (equivalence k K h).IsMonoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (equivalence k K h)).symm.symm.IsMonoidal

/-- Tensoring is additive in each variable. -/
theorem monoidalPreadditive :
    letI := monoidalCategory k K h
    MonoidalPreadditive Y := by
  let := monoidalCategory k K h
  let : (equivalence k K h).inverse.Monoidal := toCenterMonoidal k K h
  exact monoidalPreadditive_of_faithful (equivalence k K h).inverse

/-- Tensoring is linear in each variable. -/
theorem monoidalLinear :
    letI := monoidalCategory k K h
    letI := monoidalPreadditive k K h
    MonoidalLinear k Y := by
  let := monoidalCategory k K h
  let := monoidalPreadditive k K h
  let : (equivalence k K h).inverse.Monoidal := toCenterMonoidal k K h
  exact MonoidalLinear.ofFaithful k (equivalence k K h).inverse

/-- EGNO 7.15.3, with the tensor product specified by the formulas below. -/
theorem tensorEquivalence :
    letI := monoidalCategory k K h
    ∃ E : Center C ≌ Y, E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  ⟨equivalence k K h, inferInstance, ⟨fromCenterMonoidal k K h⟩⟩

/-- The underlying left comodule is the ordinary tensor product. -/
theorem tensor_comodule (X W : Y) :
    letI := monoidalCategory k K h
    (X ⊗ W).comodule = X.comodule ⊗ W.comodule := rfl

theorem unit_comodule :
    letI := monoidalCategory k K h
    (𝟙_ Y).comodule = 𝟙_ C := rfl

/-- EGNO 7.15.2, corrected on page 166. The action is
`a • (x ⊗ w) = ∑ (a₁ • x) ⊗ (a₂ • w)` in the original order. -/
theorem tensor_ρ_apply (X W : Y) (a : K) (x : X.comodule.obj) (w : W.comodule.obj) :
    letI := monoidalCategory k K h
    tensorEquiv X.comodule W.comodule
      ((X ⊗ W).ρ a ((tensorEquiv X.comodule W.comodule).symm (x ⊗ₜ[k] w))) =
      TensorProduct.map (X.ρ.toLinearMap.flip x) (W.ρ.toLinearMap.flip w) (comul a) := by
  let := monoidalCategory k K h
  refine (YetterDrinfeld.action_tensor k (Coopposite K) (toCenterObj k K h X)
    (toCenterObj k K h W) (Coopposite.of a) x w).trans ?_
  rw [action_toCenterObj, action_toCenterObj]
  exact congrArg (TensorProduct.map (X.ρ.toLinearMap.flip x) (W.ρ.toLinearMap.flip w))
    (TensorProduct.comm_comm k K K (comul (R := k) a))

/-- The tensor coaction multiplies coefficients in the order of the factors. -/
theorem tensor_leftCoact (X W : Y) (x : X.comodule.obj) (w : W.comodule.obj) :
    letI := monoidalCategory k K h
    (tensorEquiv X.comodule W.comodule).toLinearMap.lTensor K
        ((X ⊗ W).comodule.leftCoaction.coact
          ((tensorEquiv X.comodule W.comodule).symm (x ⊗ₜ[k] w))) =
      LeftCoaction.combine (X.comodule.leftCoaction.coact x) (W.comodule.leftCoaction.coact w) :=
  FiniteRightComodule.tensorEquiv_leftCoact X.comodule W.comodule x w

/-- The unit action is through the counit. -/
theorem unit_ρ_apply (a : K) (r : k) :
    letI := monoidalCategory k K h
    unitEquiv k (Coopposite K)
      ((𝟙_ Y).ρ a ((unitEquiv k (Coopposite K)).symm r)) = counit (R := k) a * r :=
  YetterDrinfeld.action_unit k (Coopposite K) (Coopposite.of a) r

/-- The unit comodule has coefficient one. -/
theorem unit_leftCoact (r : k) :
    letI := monoidalCategory k K h
    (𝟙_ Y).comodule.leftCoaction.coact ((unitEquiv k (Coopposite K)).symm r) =
      (1 : K) ⊗ₜ[k] (unitEquiv k (Coopposite K)).symm r :=
  FiniteRightComodule.unit_leftCoact k K r

end CatLib.YetterDrinfeldModule
