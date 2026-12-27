/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R4638.
-/
module

public import CatLib.TwoCategory.MonoidalBimodule.Restriction
public import CatLib.TensorCategory.Module.Dual.ProductBraided

/-! # The restriction equivalence for monoidal bimodules

For a monoidal category with a right exact tensor product, the central
actions of two finite braided factors combine to a single action of the
Deligne product precisely when their images centralize each other.
The bimodule convention reverses the braiding of the first factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.MonoidalBimodule
open CategoryTheory Limits MonoidalCategory TensorCategory
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C D E M : Type (v+1)}
  [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} M]
  [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive M]
  [Linear k C] [Linear k D] [Linear k E] [Linear k M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory M]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  [AdmitsFiniteAbelian k C] [AdmitsFiniteAbelian k D]
  [MonoidalPreadditive M] [MonoidalLinear k M]
  {K : C × D ⥤ E} [K.Braided]

open CategoryTheory (Center)

/-- Combining two commuting central actions is inverse to restriction. -/
theorem restriction_isEquivalence (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (he : IsRightExactBilinear k (curriedTensor E))
    (ab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hm : IsRightExactBilinear k (curriedTensor M)) :
    (restriction (Z := Center M) h).IsEquivalence := by
  have : HasFiniteColimits M := by obtain ⟨a, rfl⟩ := ab; infer_instance
  have hz := isRightExactBilinear_center hm
  let ff := fullyFaithful h (h.isRexDense_curry.full_center ab hm) hz
  refine ⟨ff.faithful, ff.full, ⟨fun p => ?_⟩⟩
  let : p.tensor.Braided := p.isProdBraided.braided
  obtain ⟨F,b,i,hf,hi⟩ := h.exists_braidedCenterExtension he ab hm (G := p.tensor) (p.bilinear hz)
  exact ⟨Rex.of F hf, Pair.exists_iso h (F := Rex.of F hf) (p := p) i hi⟩

/-- An inverse functor combines the two central actions by multiplication
on exterior pairs. The inverse equivalence supplies both natural isomorphisms. -/
theorem exists_extension (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (he : IsRightExactBilinear k (curriedTensor E))
    (ab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hm : IsRightExactBilinear k (curriedTensor M)) :
    ∃ L : Pair k C D (Center M) ⥤ Rex k E (Center M),
      Nonempty (restriction h ⋙ L ≅ 𝟭 _) ∧ Nonempty (L ⋙ restriction h ≅ 𝟭 _) ∧
      ∀ p, ∃ i : K ⋙ (L.obj p).functor ≅ p.tensor, i.hom.IsMonoidal := by
  have := restriction_isEquivalence h he ab hm
  let e := (restriction (Z := Center M) h).asEquivalence
  refine ⟨e.inverse, ⟨e.unitIso.symm⟩, ⟨e.counitIso⟩, fun p => ?_⟩
  let F := (e.inverse.obj p).functor
  let a := (e.counitIso.hom.app p).hom.1
  let b := (e.counitIso.hom.app p).hom.2
  have := prodSectIso_isMonoidal (isProdBraided_comp (K := K) F)
  have := isMonoidal_prod_tensor
    (T := Prod.sectL C (𝟙_ D) ⋙ K ⋙ F) (S := Prod.sectR (𝟙_ C) D ⋙ K ⋙ F)
    (T' := p.left.functor) (S' := p.right.functor)
    (t := a.val.hom) (s := b.val.hom) a.property b.property
  exact ⟨(prodSectIso (K ⋙ F)).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod a.val b.val) (tensor (Center M)),
    inferInstanceAs (NatTrans.IsMonoidal ((prodSectIso (K ⋙ F)).inv ≫
      Functor.whiskerRight (NatTrans.prod a.val.hom b.val.hom) (tensor (Center M))))⟩

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E] [K.Braided] in
/-- Even without tensor structures on the functors, isomorphisms on
exterior pairs extend uniquely. -/
theorem existsUnique_centerIso (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (ab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hm : IsRightExactBilinear k (curriedTensor M))
    {F G : E ⥤ Center M} (i : K ⋙ F ≅ K ⋙ G)
    (hf : IsRightExactLinear k F) (hg : IsRightExactLinear k G) :
    ∃! j : F ≅ G, Functor.isoWhiskerLeft K j = i :=
  h.isRexDense_curry.existsUnique_iso (h.isRexDense_curry.full_center ab hm) hf hg i

/-- The finite braided product for the bimodule convention, with
the first braiding reversed. No rigidity or field closure is needed. -/
theorem exists_reversed (hc : IsRightExactBilinear k (curriedTensor C))
    (hd : IsRightExactBilinear k (curriedTensor D)) :
    ∃ (P : Type (v+1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (J : C × D ⥤ P) (_ : J.Monoidal),
      AdmitsFiniteAbelian k P ∧ IsRightExactBilinear k (curriedTensor P) ∧
      IsDeligneTensorProduct k (Functor.curry.obj J) ∧
        (letI := reverseBraiding C; IsProdBraided J) := by
  let := reverseBraiding C
  exact exists_braidedProduct k C D hc hd

end CatLib.TwoCategory.MonoidalBimodule
