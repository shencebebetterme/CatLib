/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R4638.
-/
module

public import CatLib.TwoCategory.MonoidalBimodule.Equivalence

/-! # Monoidal bimodules via two commuting central actions

Kong and Zheng, *The center functor is fully faithful*, definition of
monoidal modules, item (3). The braiding on the first factor is reversed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.MonoidalBimodule
open CategoryTheory Limits MonoidalCategory TensorCategory Functor.LaxMonoidal
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C D E M : Type (v+1)}
  [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} M]
  [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive M]
  [Linear k C] [Linear k D] [Linear k E] [Linear k M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory M]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  [AdmitsFiniteAbelian k C] [AdmitsFiniteAbelian k D] [AdmitsFiniteAbelian k M]

/-- With the first braiding reversed, the two definitions of monoidal
bimodule structure are equivalent as groupoids. This holds for every
braided product model. The comparison also identifies the tensorator
on exterior pairs and gives uniqueness for arbitrary functor isomorphisms. -/
theorem comparison (hm : IsRightExactBilinear k (curriedTensor M))
    {K : C × D ⥤ E} [K.Monoidal] (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (b : letI := reverseBraiding C; IsProdBraided K)
    (he : IsRightExactBilinear k (curriedTensor E)) :
    letI := reverseBraiding C
    letI := b.braided
    letI := monoidalPreadditive_of_isRightExactBilinear k M hm
    letI := monoidalLinear_of_isRightExactBilinear hm
    (restriction (Z := Center M) h).IsEquivalence ∧
    (∃ L : Pair k C D (Center M) ⥤ Rex k E (Center M),
      Nonempty (restriction h ⋙ L ≅ 𝟭 _) ∧ Nonempty (L ⋙ restriction h ≅ 𝟭 _) ∧
      ∀ p, IsRightExactBilinear k (Functor.curry.obj p.tensor) ∧ IsProdBraided p.tensor ∧
        (∀ x x' y y', μ p.tensor (x,y) (x',y') =
          tensorμ (p.left.functor.obj x) (p.right.functor.obj y)
            (p.left.functor.obj x') (p.right.functor.obj y') ≫
            (μ p.left.functor x x' ⊗ₘ μ p.right.functor y y')) ∧
        ∃ i : K ⋙ (L.obj p).functor ≅ p.tensor, i.hom.IsMonoidal) ∧
    (∀ (F G : Rex k E (Center M)) (i : K ⋙ F.functor ≅ K ⋙ G.functor), i.hom.IsMonoidal →
      ∃! a : F ⟶ G, Functor.isoWhiskerLeft K a.val = i) ∧
    ∀ (F G : E ⥤ Center M) (i : K ⋙ F ≅ K ⋙ G), IsRightExactLinear k F →
      IsRightExactLinear k G → ∃! j : F ≅ G, Functor.isoWhiskerLeft K j = i := by
  let := reverseBraiding C
  let := b.braided
  let := monoidalPreadditive_of_isRightExactBilinear k M hm
  let := monoidalLinear_of_isRightExactBilinear hm
  have ab := AdmitsFiniteAbelian.abelian (k := k) (C := M)
  have : HasFiniteColimits M := by obtain ⟨a, rfl⟩ := ab; infer_instance
  have hz := isRightExactBilinear_center hm
  obtain ⟨L,hl,hr,hp⟩ := exists_extension h he ab hm
  exact ⟨restriction_isEquivalence h he ab hm,
    ⟨L, hl, hr, fun p => ⟨p.bilinear hz, p.isProdBraided, p.μ_tensor, hp p⟩⟩,
    fun _ _ i => existsUnique_hom h (h.isRexDense_curry.full_center ab hm) hz i,
    fun _ _ i => existsUnique_centerIso h ab hm i⟩

end CatLib.TwoCategory.MonoidalBimodule
