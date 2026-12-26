/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassSum.Properties
public import CatLib.TensorCategory.TwistScalar.Properties

@[expose] public section
open CatLib
/-! # Twist and dimension scalars on a system of representatives -/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Isomorphic objects have the same dimension with respect to `θ`, as scalars. -/
theorem ribbonScalarDim_eq_of_iso (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    ribbonScalarDim k θ X = ribbonScalarDim k θ Y := by
  unfold ribbonScalarDim
  rw [ribbonDim_eq_of_iso θ e]

/-- The unit object has dimension `1` with respect to a twist, when it is not zero. -/
theorem IsTwist.ribbonScalarDim_unit {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    ribbonScalarDim k θ (𝟙_ C) = 1 := by
  unfold ribbonScalarDim
  rw [ribbonDim_unit θ h.app_unit]
  exact endScalar_id k h1

/-- A sum over the classes of simple objects of a function of the twist and the dimension of
the chosen representative is the sum over a finite system of representatives of the simple
objects: a family of simple objects, pairwise non-isomorphic and containing an isomorphic copy
of every simple object. -/
theorem finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete {M : Type*} [AddCommMonoid M]
    {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (θ : 𝟭 C ≅ 𝟭 C) (F : k → k → M) :
    ∑ᶠ a : SimpleClass C, F (twistScalar k θ a.rep) (ribbonScalarDim k θ a.rep) =
      ∑ i, F (twistScalar k θ (S i)) (ribbonScalarDim k θ (S i)) :=
  SimpleClass.finsum_out_eq_sum_of_complete S hinj hsurj
    (fun X => F (twistScalar k θ X) (ribbonScalarDim k θ X))
    (fun X Y _ _ ⟨e⟩ => by rw [twistScalar_eq_of_iso k θ e, ribbonScalarDim_eq_of_iso k θ e])

variable {k} in
/-- In a pre-modular category the dimension is the sum of the squares of the dimensions of the
simple objects. -/
theorem IsPremodular.premodularDim_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    premodularDim k θ = premodularDimAux k θ :=
  ite_eq_left h

/-- The dimension is `0` by default when `θ` does not make the category pre-modular. -/
theorem premodularDim_of_not_isPremodular {θ : 𝟭 C ≅ 𝟭 C} (h : ¬ IsPremodular k θ) :
    premodularDim k θ = 0 :=
  ite_eq_right h

/-- The sum of the squares of the dimensions of the simple objects, on a finite system of
representatives. -/
theorem premodularDimAux_eq_sum_of_complete {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (θ : 𝟭 C ≅ 𝟭 C) :
    premodularDimAux k θ = ∑ i, ribbonScalarDim k θ (S i) ^ 2 :=
  finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete k S hinj hsurj θ fun _ d => d ^ 2

end CatLib.TensorCategory
