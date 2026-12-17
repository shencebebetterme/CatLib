/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:50:28 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Twist
public import CatLib.TensorCategory.Deequivariantization.CentralTensor
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Tensor products of twisted modules

If `ρ(g)` preserves the central structure of the algebra, the two balancing
arrows for `T_g M, T_g N` are obtained by precomposing the original ones
with the automorphism `(1 ⊗ ρ(g⁻¹)) ⊗ 1`. Thus the same quotient induces
the tensor comparison `T_g M ⊗_A T_g N ≅ T_g(M ⊗_A N)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory Limits MonObj CentralMonObj
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
  (A : Mon C) (ρ : G →* End A) [CentralMonObj A.X]

/-- An action by algebra automorphisms respecting the given half-braiding. -/
class IsCentralAction : Prop where
  /-- The action on `A` commutes with the crossing `c_X` for every `X`. -/
  central (g : G) (X : C) :
    actHom A ρ g ▷ X ≫ ((crossing A.X).β X).hom =
      ((crossing A.X).β X).hom ≫ X ◁ actHom A ρ g

variable [IsCentralAction A ρ] (g : G) (M N : RightModules A.X)

local notation "T" => twist A ρ g

/-- The induced left action also twists by `ρ(g⁻¹)`. -/
theorem twist_leftAction :
    leftAction ((T).obj N).action = actHom A ρ g⁻¹ ▷ N.A ≫ leftAction N.action := by
  change ((crossing A.X).β N.A).hom ≫ N.A ◁ actHom A ρ g⁻¹ ≫ N.a =
    _ ≫ ((crossing A.X).β N.A).hom ≫ N.a
  rw [← Category.assoc, ← IsCentralAction.central, Category.assoc]

/-- A map on the carriers is balanced for the two twisted actions exactly
when it is balanced for the original module structures. -/
theorem twist_balanced_iff {X : C} (f : M.A ⊗ N.A ⟶ X) :
    (((T).obj M).a ▷ N.A ≫ f =
      (α_ M.A A.X N.A).hom ≫ M.A ◁ leftAction ((T).obj N).action ≫ f) ↔
    (M.a ▷ N.A ≫ f = (α_ M.A A.X N.A).hom ≫ M.A ◁ leftAction N.action ≫ f) := by
  let u := whiskerRightIso (whiskerLeftIso M.A (actIso A ρ g⁻¹)) N.A
  conv_rhs => rw [← cancel_epi u.hom]
  rw [twist_leftAction]
  change (M.A ◁ actHom A ρ g⁻¹ ≫ M.a) ▷ N.A ≫ f = _ ↔
    (M.A ◁ actHom A ρ g⁻¹) ▷ N.A ≫ _ = (M.A ◁ actHom A ρ g⁻¹) ▷ N.A ≫ _
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc, whiskerLeft_comp, Category.assoc]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local notation "U" => Monad.forget (rightModuleMonad A.X)

/-- Both relative tensor products have the same underlying coequalizer up to
the unique isomorphism identifying the quotient maps. -/
def twistTensorCarrier : ((T).obj M ⊗ (T).obj N).A ≅ (M ⊗ N).A where
  hom := tensorDesc ((T).obj M) ((T).obj N) (tensorQuotient M N)
    ((twist_balanced_iff A ρ g M N _).mpr (tensorQuotient_balanced M N))
  inv := tensorDesc M N (tensorQuotient ((T).obj M) ((T).obj N))
    ((twist_balanced_iff A ρ g M N _).mp (tensorQuotient_balanced ((T).obj M) ((T).obj N)))
  hom_inv_id := by
    apply (cancel_epi (tensorQuotient ((T).obj M) ((T).obj N))).mp
    rw [tensorQuotient_desc_assoc, tensorQuotient_desc, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (tensorQuotient M N)).mp
    rw [tensorQuotient_desc_assoc, tensorQuotient_desc, Category.comp_id]

@[reassoc] theorem quotient_twistTensorCarrier :
    tensorQuotient ((T).obj M) ((T).obj N) ≫ (twistTensorCarrier A ρ g M N).hom =
      tensorQuotient M N := tensorQuotient_desc _ _ _
        ((twist_balanced_iff A ρ g M N _).mpr (tensorQuotient_balanced M N))

/-- The tensor comparison of the scalar-twisting functor is linear over `A`. -/
def twistTensorIso : (T).obj M ⊗ (T).obj N ≅ (T).obj (M ⊗ N) :=
  Monad.Algebra.isoMk (twistTensorCarrier A ρ g M N) (by
    let q := tensorQuotient ((T).obj M) ((T).obj N)
    let e := twistTensorCarrier A ρ g M N
    apply (cancel_epi (q ▷ A.X)).mp
    change q ▷ A.X ≫ e.hom ▷ A.X ≫ (M ⊗ N).A ◁ actHom A ρ g⁻¹ ≫ (M ⊗ N).a =
      q ▷ A.X ≫ ((T).obj M ⊗ (T).obj N).a ≫ e.hom
    rw [← comp_whiskerRight_assoc, quotient_twistTensorCarrier,
      ← whisker_exchange_assoc, tensorQuotient_action]
    erw [tensorQuotient_action_assoc, quotient_twistTensorCarrier]
    change _ = (α_ M.A N.A A.X).hom ≫ M.A ◁ (N.A ◁ actHom A ρ g⁻¹ ≫ N.a) ≫ _
    erw [associator_naturality_right_assoc, whiskerLeft_comp, Category.assoc]
    rfl)

/-- The tensor unit `A` is identified with its twist by the automorphism `ρ(g⁻¹)`. -/
def twistUnitIso : 𝟙_ (RightModules A.X) ≅ (T).obj (𝟙_ (RightModules A.X)) :=
  Monad.Algebra.isoMk (actIso A ρ g⁻¹) (by
    change actHom A ρ g⁻¹ ▷ A.X ≫ A.X ◁ actHom A ρ g⁻¹ ≫ μ[A.X] = μ[A.X] ≫ actHom A ρ g⁻¹
    rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc])

@[reassoc] theorem quotient_twistTensorIso :
    tensorQuotient ((T).obj M) ((T).obj N) ≫ (twistTensorIso A ρ g M N).hom.f =
      tensorQuotient M N := quotient_twistTensorCarrier A ρ g M N

/-- Twisting by a central algebra automorphism is strong monoidal
for the central relative tensor product. -/
@[instance_reducible] def twistMonoidal : (T).Monoidal := by
  letI : ((T) ⋙ U).LaxMonoidal := inferInstanceAs (U).LaxMonoidal
  letI (P Q : RightModules A.X) : Epi (Functor.LaxMonoidal.μ (U) P Q) := by
    rw [forget_tensorator]; infer_instance
  letI (P Q R : RightModules A.X) : Epi (Functor.LaxMonoidal.μ (U) P Q ▷ (U).obj R) := by
    rw [forget_tensorator]; infer_instance
  letI : (T).LaxMonoidal := laxMonoidalOfComposite (T) (U) (twistUnitIso A ρ g).hom
    (fun P Q => (twistTensorIso A ρ g P Q).hom) (by
      change (η[A.X] ≫ (𝟙 _ ≫ 𝟙 _)) ≫ actHom A ρ g⁻¹ = η[A.X] ≫ (𝟙 _ ≫ 𝟙 _)
      rw [Category.comp_id, Category.comp_id, IsMonHom.one_hom]) (by
      intro P Q
      change Functor.LaxMonoidal.μ (U) ((T).obj P) ((T).obj Q) ≫ _ = Functor.LaxMonoidal.μ (U) P Q
      rw [forget_tensorator, forget_tensorator]
      exact quotient_twistTensorIso A ρ g P Q)
  letI : IsIso (Functor.LaxMonoidal.ε (T)) := (twistUnitIso A ρ g).isIso_hom
  letI (P Q : RightModules A.X) : IsIso (Functor.LaxMonoidal.μ (T) P Q) :=
    (twistTensorIso A ρ g P Q).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal _

end CatLib.GaloisAlgebra
