module

public import CatLib.HopfAlgebra.FiniteModuleRep.Tensor

/-!
# The monoidal category of finite-dimensional bialgebra representations

Coassociativity makes the usual associator of vector spaces an intertwiner.
The two counit laws do the same for the unitors. The faithful forgetful
functor then induces all coherence laws, with identity tensor comparisons.
No finite-dimensionality assumption on the bialgebra is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory MonoidalCategory Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    (X Y Z : FiniteModuleRep k A)

/-- Coassociativity identifies the two actions on a triple tensor product. -/
theorem associator_comm (a : A) (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    TensorProduct.assoc k X.V Y.V Z.V ((tensor (tensor X Y) Z).ρ a t) =
      (tensor X (tensor Y Z)).ρ a (TensorProduct.assoc k X.V Y.V Z.V t) := by
  let α := (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap
  suffices h : α ∘ₗ (tensor (tensor X Y) Z).ρ a = (tensor X (tensor Y Z)).ρ a ∘ₗ α from
    LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold fun x y z => ?_
  change TensorProduct.assoc k X.V Y.V Z.V
      ((tensor (tensor X Y) Z).ρ a (x ⊗ₜ[k] y ⊗ₜ[k] z)) =
    (tensor X (tensor Y Z)).ρ a (x ⊗ₜ[k] (y ⊗ₜ[k] z))
  have left := tensor_ρ_apply_tmul (tensor X Y) Z a (x ⊗ₜ[k] y) z
  have right := tensor_ρ_apply_tmul X (tensor Y Z) a x (y ⊗ₜ[k] z)
  rw [eval_tensor] at left right
  refine (congrArg (TensorProduct.assoc k X.V Y.V Z.V) left).trans (Eq.trans ?_ right.symm)
  rw [← LinearMap.map_rTensor, ← LinearMap.map_lTensor]
  exact (TensorProduct.map_map_assoc (X.eval x) (Y.eval y) (Z.eval z) _).symm.trans
    (congrArg (TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z)))
      (coassoc_apply a))

/-- The left counit law makes the left unitor linear over the bialgebra. -/
theorem leftUnitor_comm (a : A) (t : k ⊗[k] X.V) :
    TensorProduct.lid k X.V ((tensor (unit k A) X).ρ a t) =
      X.ρ a (TensorProduct.lid k X.V t) := by
  let l := (TensorProduct.lid k X.V).toLinearMap
  suffices h : l ∘ₗ (tensor (unit k A) X).ρ a = X.ρ a ∘ₗ l from LinearMap.congr_fun h t
  refine TensorProduct.ext' fun (r : k) x => ?_
  change TensorProduct.lid k X.V ((tensor (unit k A) X).ρ a (r ⊗ₜ[k] x)) =
    X.ρ a (r • x)
  have h := tensor_ρ_apply_tmul (unit k A) X a r x
  rw [eval_unit, ← LinearMap.map_rTensor, rTensor_counit_comul, TensorProduct.map_tmul] at h
  refine (congrArg (TensorProduct.lid k X.V) h).trans ?_
  rw [TensorProduct.lid_tmul, map_smul]
  exact congrArg (fun c : k => c • X.ρ a x) (one_mul r)

/-- The right counit law makes the right unitor linear over the bialgebra. -/
theorem rightUnitor_comm (a : A) (t : X.V ⊗[k] k) :
    TensorProduct.rid k X.V ((tensor X (unit k A)).ρ a t) =
      X.ρ a (TensorProduct.rid k X.V t) := by
  let r := (TensorProduct.rid k X.V).toLinearMap
  suffices h : r ∘ₗ (tensor X (unit k A)).ρ a = X.ρ a ∘ₗ r from LinearMap.congr_fun h t
  refine TensorProduct.ext' fun x (c : k) => ?_
  change TensorProduct.rid k X.V ((tensor X (unit k A)).ρ a (x ⊗ₜ[k] c)) =
    X.ρ a (c • x)
  have h := tensor_ρ_apply_tmul X (unit k A) a x c
  rw [eval_unit, ← LinearMap.map_lTensor, lTensor_counit_comul, TensorProduct.map_tmul] at h
  refine (congrArg (TensorProduct.rid k X.V) h).trans ?_
  rw [TensorProduct.rid_tmul, map_smul]
  exact congrArg (fun r : k => r • X.ρ a x) (one_mul c)

/-- The usual associator, regarded as an isomorphism of representations. -/
def associatorIso : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  isoMk (α_ X.V Y.V Z.V) (associator_comm X Y Z)

/-- The usual left unitor on a representation. -/
def leftUnitorIso : tensor (unit k A) X ≅ X :=
  isoMk (λ_ X.V) (leftUnitor_comm X)

/-- The usual right unitor on a representation. -/
def rightUnitorIso : tensor X (unit k A) ≅ X :=
  isoMk (ρ_ X.V) (rightUnitor_comm X)

/-- The tensor operations on finite-dimensional representations. -/
@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (FiniteModuleRep k A) where
  tensorObj := tensor
  tensorUnit := unit k A
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

attribute [local instance] monoidalStruct

/-- All tensor operations agree with those on the underlying vector spaces. -/
def inducingData : Monoidal.InducingFunctorData (forget k A) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X _ _ f := by
    change (𝟙 X.V ⊗ₘ f.hom) = 𝟙 _ ≫ (X.V ◁ f.hom) ≫ 𝟙 _
    simp
  whiskerRight_eq f Y := by
    change (f.hom ⊗ₘ 𝟙 Y.V) = 𝟙 _ ≫ (f.hom ▷ Y.V) ≫ 𝟙 _
    simp
  tensorHom_eq f g := by
    change (f.hom ⊗ₘ g.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    simp
  associator_eq X Y Z := by
    change (α_ X.V Y.V Z.V).hom = _
    simp
    change _ = 𝟙 _ ≫ (𝟙 (X.V ⊗ Y.V : ModuleCat k) ▷ Z.V) ≫ (α_ X.V Y.V Z.V).hom
    simp
  leftUnitor_eq X := by
    change (λ_ X.V).hom = _
    simp
    change _ = 𝟙 _ ≫ (𝟙 (𝟙_ (ModuleCat.{u} k)) ▷ X.V) ≫ (λ_ X.V).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.V).hom = _
    simp
    change _ = 𝟙 _ ≫ (X.V ◁ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫ (ρ_ X.V).hom
    simp

/-- EGNO §5.2: finite-dimensional left modules over a bialgebra form a monoidal category. -/
instance : MonoidalCategory (FiniteModuleRep k A) := Monoidal.induced _ inducingData

/-- The forgetful functor preserves the tensor product and unit with identity comparisons. -/
instance : (forget k A).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal _ inducingData).toMonoidal

instance : MonoidalPreadditive (FiniteModuleRep k A) :=
  monoidalPreadditive_of_faithful (forget k A)

instance : MonoidalLinear k (FiniteModuleRep k A) :=
  MonoidalLinear.ofFaithful k (forget k A)

end CatLib.FiniteModuleRep
