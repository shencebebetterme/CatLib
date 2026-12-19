/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:46:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneGenerators
public import CatLib.CategoryTheory.Abelian.DeligneGenerator
public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Linear.Transfer
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Abelian.Transfer

/-! # Recognition of an exterior product across hom universes -/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits
open scoped CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
universe v l a z
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C D : Type*} {U : Type a}
    [Category.{v} C] [Category.{v} D] [Category.{v} U]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (S : DeligneTensorProduct.{v,max (v+1) l} k C D U)
    {P : C} {Q : D} [Projective P] [Projective Q]
    (p : IsSeparator P) (q : IsSeparator Q)

variable {R : Type*} [Category* R] [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
    (J : RightExactBilinearFunctor k C D R) [Projective (J.obj.obj (P,Q))]
    (s : IsSeparator (J.obj.obj (P,Q)))
    (b : ((P ⟶ P) ⊗[k] (Q ⟶ Q)) ≃ₗ[k] (J.obj.obj (P,Q) ⟶ J.obj.obj (P,Q)))
    (t : ∀ (f : P ⟶ P) (g : Q ⟶ Q), b (f ⊗ₜ[k] g) = J.obj.map (f ×ₘ g))

include S p q s b t in
/-- Compare the two exterior bifunctors after changing the hom universe
of the target. The two universal properties are used at different levels. -/
theorem compare_via {V : Type z} [Category.{v} V] [Abelian V] [Linear k V]
    (e : R ≌ V) [e.functor.Linear k] :
    ∃ r : U ≌ R, r.functor.Linear k ∧ Nonempty (S.tensor.obj ⋙ r.functor ≅ J.obj) := by
  let : e.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k e
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.symm.functor.Linear k := ‹e.inverse.Linear k›
  let : FiniteAbelianCategory k V := FiniteAbelianCategory.ofLinearEquivalence k e.symm
  let F : RightExactLinearFunctor k R V :=
    ⟨e.functor,inferInstanceAs (PreservesFiniteColimits e.functor),inferInstance⟩
  let K := (deligneRestriction k V J).obj F
  let : Projective (K.obj.obj (P,Q)) :=
    e.toAdjunction.map_projective _ (inferInstanceAs (Projective (J.obj.obj (P,Q))))
  have gen : IsSeparator (K.obj.obj (P,Q)) := s.of_equivalence e
  let i : (J.obj.obj (P,Q) ⟶ J.obj.obj (P,Q)) ≃ₗ[k] (K.obj.obj (P,Q) ⟶ K.obj.obj (P,Q)) :=
    LinearEquiv.ofBijective (e.functor.mapLinearMap k)
      ⟨e.functor.map_injective,e.functor.map_surjective⟩
  have eq : K.mapTensor P P Q Q = (b.trans i).toLinearMap := by
    apply TensorProduct.ext'
    intro f g
    rw [RightExactBilinearFunctor.mapTensor_tmul,LinearEquiv.coe_coe,LinearEquiv.trans_apply,t]
    rfl
  have bij : Function.Bijective (K.mapTensor P P Q Q) := by
    rw [eq]
    exact (b.trans i).bijective
  let := S.projective P Q
  have sep := S.isSeparator P Q p q
  let X : DeligneTensorProduct.{v,z} k C D U :=
    ⟨S.tensor,universal_of_projective_generators S.tensor P Q p q sep
      (S.exteriorHomEquiv P P Q Q).bijective⟩
  let Y : DeligneTensorProduct.{v,a} k C D V :=
    ⟨K,universal_of_projective_generators K P Q p q gen bij⟩
  let X' : DeligneTensorProduct.{v,a} k C D U :=
    ⟨S.tensor,universal_of_projective_generators S.tensor P Q p q sep
      (S.exteriorHomEquiv P P Q Q).bijective⟩
  let Y' : DeligneTensorProduct.{v,z} k C D V :=
    ⟨K,universal_of_projective_generators K P Q p q gen bij⟩
  let G := X.lift Y.tensor
  let : G.obj.Linear k := G.property.2
  let H := Y.lift X.tensor
  let : PreservesFiniteColimits G.obj := G.property.1
  let : PreservesFiniteColimits H.obj := H.property.1
  let : H.obj.Linear k := H.property.2
  let r := CategoryTheory.Equivalence.mk G.obj H.obj
    (X'.isoOfRestriction ⟨G.obj ⋙ H.obj, rightExactLinear_comp k U G.property H.property⟩
      ⟨𝟭 U, inferInstanceAs (PreservesFiniteColimits (𝟭 U)), inferInstance⟩
      (Functor.isoWhiskerRight (X.liftIso Y.tensor) H.obj ≪≫ Y.liftIso X.tensor)).symm
    (Y'.isoOfRestriction ⟨H.obj ⋙ G.obj, rightExactLinear_comp k V H.property G.property⟩
      ⟨𝟭 V, inferInstanceAs (PreservesFiniteColimits (𝟭 V)), inferInstance⟩
      (Functor.isoWhiskerRight (Y.liftIso X.tensor) G.obj ≪≫ X.liftIso Y.tensor))
  exact ⟨r.trans e.symm, inferInstanceAs ((G.obj ⋙ e.inverse).Linear k),
    ⟨Functor.isoWhiskerRight (X.liftIso Y.tensor) e.inverse ≪≫
      Functor.isoWhiskerLeft J.obj e.unitIso.symm⟩⟩

include S p q s b t in
/-- A single pair of projective generators recognizes a given finite
Deligne product, even when the new target has larger hom types. -/
theorem recognize [LocallySmall.{v} R] :
    ∃ r : U ≌ R, r.functor.Linear k ∧ Nonempty (S.tensor.obj ⋙ r.functor ≅ J.obj) := by
  let e := ShrinkHoms.equivalence.{v} R
  let := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  let := e.fullyFaithfulInverse.additive_ofFullyFaithful
  let := linearOfFullyFaithful k e.inverse e.fullyFaithfulInverse
  let := linearFunctor_ofFullyFaithful k e.inverse e.fullyFaithfulInverse
  let : HasFiniteProducts.{v} (ShrinkHoms R) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let := abelianOfEquivalence e.inverse
  let : e.symm.functor.Linear k := ‹e.inverse.Linear k›
  let : e.functor.Linear k := CategoryTheory.Equivalence.inverseLinear k e.symm
  exact S.compare_via p q J s b t e

end CatLib.DeligneTensorProduct
