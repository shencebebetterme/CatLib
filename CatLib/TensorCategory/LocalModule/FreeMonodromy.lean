/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.DeligneGaussSum
public import CatLib.TensorCategory.LocalModule.FreeFunctor

@[expose] public section
/-! # Double braidings of free local modules and in Deligne products -/

universe w v u u₁ u₂ u₃

open CategoryTheory MonoidalCategory Limits

namespace CatLib.TensorCategory

section Product

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

open Functor.LaxMonoidal in
/-- A product functor `T` that is braided for the product braiding carries the pair of the
double braidings of `X`, `X'` and of `Y`, `Y'` to the double braiding of `T (X, Y)` and
`T (X', Y')`. -/
theorem IsProdBraided.doubleBraiding {T : C × D ⥤ E} [T.Monoidal] (hT : IsProdBraided T)
    (X X' : C) (Y Y' : D) :
    ((β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom) ≫
        μ T (X, Y) (X', Y') =
      μ T (X, Y) (X', Y') ≫
        T.map (Prod.mkHom ((β_ X X').hom ≫ (β_ X' X).hom) ((β_ Y Y').hom ≫ (β_ Y' Y).hom)) := by
  have h1 := hT X X' Y Y'
  have h2 := hT X' X Y' Y
  calc ((β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom) ≫
        μ T (X, Y) (X', Y')
      = (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ μ T (X', Y') (X, Y) ≫
          T.map (Prod.mkHom (β_ X' X).hom (β_ Y' Y).hom) := by rw [Category.assoc, h2]
    _ = μ T (X, Y) (X', Y') ≫ T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) ≫
          T.map (Prod.mkHom (β_ X' X).hom (β_ Y' Y).hom) := by rw [← Category.assoc, ← h1,
            Category.assoc]
    _ = _ := by rw [← T.map_comp]; rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive E] [Linear k E]

/-- In a Deligne product whose product functor `T` is braided, if the double braidings of `X`,
`X'` and of `Y`, `Y'` are the scalars `a` and `b`, then the double braiding of `T (X, Y)` and
`T (X', Y')` is the scalar `a * b`. -/
theorem IsDeligneProduct.doubleBraiding_eq_smul {T : C × D ⥤ E} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hT' : IsProdBraided T) {X X' : C} {Y Y' : D} {a b : k}
    (hX : (β_ X X').hom ≫ (β_ X' X).hom = a • 𝟙 (X ⊗ X'))
    (hY : (β_ Y Y').hom ≫ (β_ Y' Y).hom = b • 𝟙 (Y ⊗ Y')) :
    (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom =
      (a * b) • 𝟙 (T.obj (X, Y) ⊗ T.obj (X', Y')) := by
  have h := hT'.doubleBraiding X X' Y Y'
  rw [hX, hY, hT.isBilinear.map_smul_id_smul_id a b (X ⊗ X') (Y ⊗ Y'), Linear.comp_smul] at h
  rw [← cancel_mono (Functor.LaxMonoidal.μ T (X, Y) (X', Y')), h, Linear.smul_comp,
    Category.id_comp]
  exact congrArg _ (Category.comp_id _)

end Product

end CatLib.TensorCategory
namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false
open CatLib.TensorCategory
set_option backward.isDefEq.respectTransparency false

section Free

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : P} [MonObj A] [IsCommMonObj A]

/-- The double braiding, in the category of local modules, of the free module `V ⊗ A` with a
local module `N` corresponds to the double braiding of `V` with `N` in the ambient category,
under the isomorphism `V ⊗ N ≅ (V ⊗ A) ⊗_A N` given by the generators. -/
theorem freeGen_tensorπ_doubleBraiding {V : P} (hV : Centralizes V A) (N : LocalModules A) :
    (freeGen V hV ▷ N.obj.A ≫ tensorπ (free A V hV) N) ≫
        ((β_ (free A V hV) N).hom ≫ (β_ N (free A V hV)).hom).hom.f =
      ((β_ V N.obj.A).hom ≫ (β_ N.obj.A V).hom) ≫ freeGen V hV ▷ N.obj.A ≫ tensorπ (free A V hV) N := by
  have e1 : tensorπ (free A V hV) N ≫ (β_ (free A V hV) N).hom.hom.f =
      (β_ (free A V hV).obj.A N.obj.A).hom ≫ tensorπ N (free A V hV) := tensorπ_braiding _ _
  have e2 : tensorπ N (free A V hV) ≫ (β_ N (free A V hV)).hom.hom.f =
      (β_ N.obj.A (free A V hV).obj.A).hom ≫ tensorπ (free A V hV) N := tensorπ_braiding _ _
  have e3 : freeGen V hV ▷ N.obj.A ≫ (β_ (free A V hV).obj.A N.obj.A).hom ≫ (β_ N.obj.A (free A V hV).obj.A).hom =
      ((β_ V N.obj.A).hom ≫ (β_ N.obj.A V).hom) ≫ freeGen V hV ▷ N.obj.A :=
    CatLib.doubleBraiding_naturality_left (freeGen V hV) N.obj.A
  calc (freeGen V hV ▷ N.obj.A ≫ tensorπ (free A V hV) N) ≫
        ((β_ (free A V hV) N).hom ≫ (β_ N (free A V hV)).hom).hom.f
      = freeGen V hV ▷ N.obj.A ≫ (tensorπ (free A V hV) N ≫ (β_ (free A V hV) N).hom.hom.f) ≫
          (β_ N (free A V hV)).hom.hom.f := by rw [comp_val]; simp only [Category.assoc]
    _ = (freeGen V hV ▷ N.obj.A ≫ (β_ (free A V hV).obj.A N.obj.A).hom ≫ (β_ N.obj.A (free A V hV).obj.A).hom) ≫
          tensorπ (free A V hV) N := by rw [e1, Category.assoc, e2]; simp only [Category.assoc]
    _ = _ := by rw [e3, Category.assoc]

/-- The centralizer of a free local module is detected on the generators. -/
theorem centralizes_free_iff {V : P} (hV : Centralizes V A) (N : LocalModules A) :
    Centralizes (free A V hV) N ↔ Centralizes V N.obj.A := by
  rw [centralize_iff, centralize_iff]
  have := isIso_freeGen_whiskerRight_tensorπ V hV N
  constructor
  · intro h
    have e := freeGen_tensorπ_doubleBraiding hV N
    rw [h, id_val, Category.comp_id] at e
    exact (cancel_mono (freeGen V hV ▷ N.obj.A ≫ tensorπ (free A V hV) N)).mp
      (e.symm.trans (Category.id_comp _).symm)
  · intro h
    apply hom_ext
    rw [← cancel_epi (freeGen V hV ▷ N.obj.A ≫ tensorπ (free A V hV) N),
      freeGen_tensorπ_doubleBraiding, h, id_val, Category.id_comp, Category.comp_id]

end Free

variable {k : Type w} [Field k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
  {A : P} [MonObj A]

omit [MonObj A] in
/-- If `V` centralizes `A` and the double braiding of `V` with `Y` is the scalar `c`, then the
double braiding of `V` with `Y ⊗ A` is the scalar `c`. -/
theorem doubleBraiding_tensor_eq_smul {V Y : P} (hV : Centralizes V A) {c : k}
    (hY : (β_ V Y).hom ≫ (β_ Y V).hom = c • 𝟙 (V ⊗ Y)) :
    (β_ V (Y ⊗ A)).hom ≫ (β_ (Y ⊗ A) V).hom = c • 𝟙 (V ⊗ (Y ⊗ A)) := by
  have h := CatLib.doubleBraiding_tensor_right_hom V Y A
  have hA : CatLib.Centralizes V A := hV
  rw [hA, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.id_comp,
    ← comp_whiskerRight, hY, MonoidalLinear.smul_whiskerRight, id_whiskerRight] at h
  have h2 : (CatLib.doubleBraiding V (Y ⊗ A)).hom =
      (α_ V Y A).inv ≫ ((α_ V Y A).hom ≫ (CatLib.doubleBraiding V (Y ⊗ A)).hom ≫ (α_ V Y A).inv) ≫
        (α_ V Y A).hom := by simp
  change (CatLib.doubleBraiding V (Y ⊗ A)).hom = _
  rw [h2, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- If `V` centralizes `A` and the double braiding of `V` with `Y` is the scalar `c`, then the
double braiding of `V` with the underlying object of a local module freely generated by a
morphism `v : Y ⟶ N₀` is the scalar `c`. -/
theorem doubleBraiding_gen_eq_smul {V Y : P} (hV : Centralizes V A) {c : k}
    (hY : (β_ V Y).hom ≫ (β_ Y V).hom = c • 𝟙 (V ⊗ Y)) (N₀ : LocalModules A) (v : Y ⟶ N₀.obj.A)
    (hv : IsIso (v ▷ A ≫ N₀.obj.a)) :
    (β_ V N₀.obj.A).hom ≫ (β_ N₀.obj.A V).hom = c • 𝟙 (V ⊗ N₀.obj.A) := by
  have h1 := (CatLib.doubleBraiding_naturality_right V (v ▷ A ≫ N₀.obj.a)).symm
  have h2 : (CatLib.doubleBraiding V (Y ⊗ A)).hom = c • 𝟙 (V ⊗ (Y ⊗ A)) :=
    doubleBraiding_tensor_eq_smul hV hY
  rw [h2, Linear.smul_comp, Category.id_comp] at h1
  change (CatLib.doubleBraiding V N₀.obj.A).hom = _
  rw [← cancel_epi (V ◁ (v ▷ A ≫ N₀.obj.a)), h1, Linear.comp_smul, Category.comp_id]

variable [IsCommMonObj A] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- If the double braiding of an object `V` that centralizes `A` with the underlying object of
a local module `N` is the scalar `c`, then the double braiding of the free module `V ⊗ A` with
`N`, in the braided category of local modules, is the scalar `c`. -/
theorem doubleBraiding_free_eq_smul {V : P} (hV : Centralizes V A) (N : LocalModules A) {c : k}
    (h : (β_ V N.obj.A).hom ≫ (β_ N.obj.A V).hom = c • 𝟙 (V ⊗ N.obj.A)) :
    (β_ (free A V hV) N).hom ≫ (β_ N (free A V hV)).hom = c • 𝟙 (free A V hV ⊗ N) := by
  have hiso := isIso_freeGen_whiskerRight_tensorπ V hV N
  refine hom_ext ((cancel_epi (freeGen V hV ▷ N.obj.A ≫ tensorπ (free A V hV) N)).mp ?_)
  rw [freeGen_tensorπ_doubleBraiding, h, Linear.smul_comp, Category.id_comp]
  change _ = (freeGen V hV ▷ N.obj.A ≫ tensorπ (free A V hV) N) ≫ (c • 𝟙 (free A V hV ⊗ N).obj.A)
  rw [Linear.comp_smul, Category.comp_id]

end CatLib.LocalModules
