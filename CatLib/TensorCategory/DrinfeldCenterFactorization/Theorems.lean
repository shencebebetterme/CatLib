/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proof that the Drinfeld centre of a modular category is the product of the category with
itself.
-/
public import CatLib.CategoryTheory.Monoidal.Braided.ReverseCategory
public import CatLib.CategoryTheory.DualityFunctor.Properties
public import CatLib.TensorCategory.Center.Factorization.Properties
public import CatLib.TensorCategory.Center.Regular
public import CatLib.TensorCategory.PivotalTwistModular
public import CatLib.TensorCategory.Center.Fusion.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The Drinfeld centre of a modular category: proof

The centre of a modular category `C` is a fusion category with the spherical structure of `C`,
hence a pre-modular category for the twist of that structure.  The embedding `X ↦ (X, c_{X,–})`
preserves the braiding and the twist, so its image is a modular subcategory of the centre; the
centralizer of this image is the image of `Y ↦ (Y, c_{–,Y}⁻¹)`, and a pre-modular category is
the Deligne product of a modular subcategory and its centralizer.  The form with the opposite
category follows by composing with the duality functor, a linear monoidal equivalence from the
opposite category.
-/

open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite

universe w v u

/-- The Drinfeld centre of a modular category `C` over an algebraically closed field has an
additive and a linear structure inherited from `C`, and with every such pair of structures it
is the Deligne product of `C` and `C`, through the functor sending `(X, Y)` to the tensor
product of `X` with the half-braiding `c_{X,–}` and `Y` with the half-braiding `c_{–,Y}⁻¹`,
which is braided for the braiding of `C` on the first factor and the reversed braiding on the
second; and it is the Deligne product of `C` and the opposite category, through the same
functor preceded by the duality functor on the second factor, which is again monoidal.

Route: Corollary 7.8, which Müger's proof applies to the centre and the image of `C`, is used in the
form `CatLib.TensorCategory.isDeligneProduct_tensor_centralizer`: a pre-modular category with a modular
subcategory is the Deligne product of the subcategory and its centralizer. That the image of `C` is
braided equivalent to `C`, hence modular, is
`CatLib.TensorCategory.DrinfeldCenter.μ_comp_map_braiding_ofBraided` and
`CatLib.TensorCategory.DrinfeldCenter.map_pivotalTwist_ofBraided` with
`CatLib.TensorCategory.isModular_iff_of_preservesTwist`; Proposition 7.3, by which the centralizer of the image
of `C` is the image of the second embedding, is
`CatLib.TensorCategory.DrinfeldCenter.centralizer_essImage_ofBraided`; the main theorem on the centre is used in
the form `CatLib.TensorCategory.DrinfeldCenter.isFusion_of_isFusion`, with `CatLib.TensorCategory.isTwist_pivotalTwist` and
`CatLib.TensorCategory.isRibbon_pivotalTwist_of_isTwist` for its ribbon structure; the whole is assembled in
`CatLib.TensorCategory.DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided`, and the functor is braided
by `CatLib.TensorCategory.DrinfeldCenter.isProdBraided_ofBraided_ofReverseBraided`. Remark 7.12 quotes two known
facts, which are used as follows: the duality functor is a monoidal equivalence from the opposite
category to the category with the reversed tensor product by
`CategoryTheory.rightDualOpFunctorMonoidal` and `CategoryTheory.rightDualOpFunctor_isEquivalence`,
and the latter is identified with `C` by Mathlib's identity functor `CategoryTheory.unmopFunctor`,
which is monoidal through the braiding (`CategoryTheory.MonoidalOpposite.instMonoidalUnmopFunctor`);
the composite is linear by `CategoryTheory.rightDualOpFunctor_comp_unmopFunctor_linear`, and
`CatLib.TensorCategory.IsDeligneProduct.prod_comp` carries the Deligne product along it.

Departure: the tube algebra, Proposition 5.4, Lemma 3.10 and the identity (7.2) are not used to show
that the two images exhaust the centre; `CatLib.TensorCategory.isDeligneProduct_tensor_centralizer` is proved
for a pre-modular ambient category and gives every object of the centre as a direct sum of products,
the invertibility of the S-matrix of `C` entering through its block on the image of `C`. The
additive and the linear structure of the centre, which the source takes for granted, are fixed by
`CatLib.TensorCategory.DrinfeldCenter.IsInherited`: the structure under which the lemmas above are proved is
inherited, by `CatLib.TensorCategory.DrinfeldCenter.isInherited`, and every inherited pair of structures is that
one, by `CatLib.TensorCategory.DrinfeldCenter.IsInherited.preadditive_eq` and
`CatLib.TensorCategory.DrinfeldCenter.IsInherited.linear_eq`. -/
theorem isDeligneProduct_drinfeldCenter_of_isModular_proved
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] [PivotalStructure C] [TraceSpherical C]
    (hC : IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          IsDeligneProduct k
              (((DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C)) ⋙
                tensor (DrinfeldCenter C)) ∧
            @IsProdBraided C _ _ _ C _ _ (reverseBraidedCategory C) (DrinfeldCenter C) _ _ _
              (((DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C)) ⋙
                tensor (DrinfeldCenter C)) _ ∧
            ∃ (_ : (unmopFunctor C).Monoidal) (G : Cᵒᵖ ⥤ Cᴹᵒᵖ) (_ : G.Monoidal),
              G.IsEquivalence ∧ (∀ X : C, G.obj (op X) = mop (Xᘁ : C)) ∧
                ∃ _ : (((DrinfeldCenter.ofBraided C).prod
                    (G ⋙ unmopFunctor C ⋙ DrinfeldCenter.ofReverseBraided C)) ⋙
                      tensor (DrinfeldCenter C)).Monoidal,
                  letI : Linear k Cᵒᵖ :=
                    { homModule := fun X Y => AddEquiv.module k { opEquiv X Y with map_add' := fun _ _ => rfl }
                      smul_comp := fun _ _ _ _ _ _ =>
                        Quiver.Hom.unop_inj (Linear.comp_smul ..)
                      comp_smul := fun _ _ _ _ _ _ =>
                        Quiver.Hom.unop_inj (Linear.smul_comp ..) }
                  IsDeligneProduct k
                    (((DrinfeldCenter.ofBraided C).prod
                        (G ⋙ unmopFunctor C ⋙ DrinfeldCenter.ofReverseBraided C)) ⋙
                      tensor (DrinfeldCenter C)) := by
  refine ⟨⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k,
    DrinfeldCenter.isInherited k C⟩, fun {P} {L} hPL => ?_⟩
  obtain rfl : P = DrinfeldCenter.instPreadditive := hPL.preadditive_eq
  obtain rfl : L = DrinfeldCenter.instLinear k := hPL.linear_eq
  suffices h : IsDeligneProduct k
      (((DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C)) ⋙
        tensor (DrinfeldCenter C)) by
    let _ : Linear k Cᵒᵖ := Linear.opLinear k C
    have := rightDualOpFunctor_comp_unmopFunctor_linear (C := C) k
    exact ⟨h, DrinfeldCenter.isProdBraided_ofBraided_ofReverseBraided, inferInstance,
      rightDualOpFunctor C, inferInstance, inferInstance, fun _ => rfl, inferInstance,
      h.prod_comp k (𝟭 C) (rightDualOpFunctor C ⋙ unmopFunctor C)⟩
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hF : AdmitsFusion k C := hC.1.1
  have hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0 :=
    ((isModular_pivotalTwist_iff_categoryDim k).mp hC).1
  have hFZ : AdmitsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hF hdim
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := DrinfeldCenter C)
  have hZ : IsPremodular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    ⟨hFZ, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist _) fun X hX =>
      AdmitsLocallyFinite.exists_eq_smul_id_of_simple k X hX⟩
  exact DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided k (pivotalTwist C
    pivotalIso pivotalIso_naturality) hC
    (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) hZ
    (fun W _ => AdmitsLocallyFinite.bijective_algebraMap_end k W)
    DrinfeldCenter.map_pivotalTwist_ofBraided

end CatLib.TensorCategory
