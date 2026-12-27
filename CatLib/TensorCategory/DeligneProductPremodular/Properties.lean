/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.DeligneProductPremodular.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.DeligneGaussSum.Properties
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion
public import CatLib.TensorCategory.Equivalence.Ribbon
public import CatLib.TensorCategory.RibbonOfSpherical
public import CatLib.TensorCategory.WittRelation.ProductExtension

@[expose] public section
open CatLib
/-! # The Deligne product of two pre-modular categories is pre-modular -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

section ProductTwist

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E} (hT : IsDeligneProduct k T) (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D)

/-- Extend the product of the two automorphisms from exterior pairs. -/
noncomputable def IsDeligneProduct.prodTwist : 𝟭 E ≅ 𝟭 E :=
  hT.extendIso (𝟭 E) (𝟭 E) (fun p => T.mapIso ((θ.app p.1).prod (θ'.app p.2))) (by
    intro p q f
    change T.map f ≫ T.map _ = T.map _ ≫ T.map f
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (Prod.ext (θ.hom.naturality f.1) (θ'.hom.naturality f.2)))

/-- The prescribed twists on exterior pairs determine the product uniquely. -/
theorem IsDeligneProduct.eq_prodTwist_iff (θE : 𝟭 E ≅ 𝟭 E) :
    θE = hT.prodTwist θ θ' ↔ IsProdTwist T θ θ' θE := by
  have eq : IsProdTwist T θ θ' (hT.prodTwist θ θ') := by
    intro X Y
    unfold prodTwist extendIso
    rw [extend_app_obj]
    rfl
  exact ⟨fun h => h.symm ▸ eq, fun h => Iso.ext (hT.app_ext _ _ fun p =>
    (h p.1 p.2).trans (eq p.1 p.2).symm)⟩

end ProductTwist

section Ribbon

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [Preadditive C] [Linear k C] [RightRigidCategory C] [Preadditive D] [Linear k D]
  [RightRigidCategory D] [Preadditive E] [Linear k E] [RightRigidCategory E] in
/-- The twist axiom for `θE` at a pair of objects in the image of `T`. -/
theorem app_tensor_map_prod [T.Monoidal] (hC : IsTwist θ) (hD : IsTwist θ')
    (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE)
    (X X' : C) (Y Y' : D) :
    θE.hom.app (T.obj (X, Y) ⊗ T.obj (X', Y')) =
      (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom ≫
        (θE.hom.app (T.obj (X, Y)) ⊗ₘ θE.hom.app (T.obj (X', Y'))) := by
  have hn := θE.hom.naturality (μ T (X, Y) (X', Y'))
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  rw [← cancel_mono (μ T (X, Y) (X', Y')), ← hn]
  have h1 : θE.hom.app (T.obj ((X, Y) ⊗ (X', Y'))) =
      T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) ≫
        T.map (Prod.mkHom (β_ X' X).hom (β_ Y' Y).hom) ≫
          T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y) ⊗ₘ
            Prod.mkHom (θ.hom.app X') (θ'.hom.app Y')) := by
    rw [← T.map_comp, ← T.map_comp]
    exact (hθ (X ⊗ X') (Y ⊗ Y')).trans (congrArg T.map (Prod.ext (hC.app_tensor X X') (hD.app_tensor Y Y')))
  rw [h1, reassoc_of% (hb X X' Y Y'), reassoc_of% (hb X' X Y' Y), hθ X Y, hθ X' Y']
  simp only [Category.assoc]
  exact congrArg (fun t => (β_ _ _).hom ≫ (β_ _ _).hom ≫ t)
    (μ_natural (F := T) (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))
      (Prod.mkHom (θ.hom.app X') (θ'.hom.app Y'))).symm

omit [RightRigidCategory C] [RightRigidCategory D] [RightRigidCategory E] in
/-- If `θE` restricts along `T` to a pair of twists, it is a twist on the Deligne product. -/
theorem isTwist_of_isDeligneProduct [MonoidalPreadditive E] [T.Monoidal] (hC : IsTwist θ)
    (hD : IsTwist θ') (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE) :
    IsTwist θE := by
  intro Z W
  rw [doubleBraiding, Iso.trans_hom, Category.assoc]
  obtain ⟨n, X, Y, π, ι, hZ⟩ := hT.exists_sum_comp_eq_id Z
  obtain ⟨m, X', Y', π', ι', hW⟩ := hT.exists_sum_comp_eq_id W
  have hid : 𝟙 (Z ⊗ W) = ∑ i, ∑ j, (π i ⊗ₘ π' j) ≫ (ι i ⊗ₘ ι' j) := by
    rw [← id_tensorHom_id, ← hZ, ← hW, sum_tensor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_sum]
    exact Finset.sum_congr rfl fun j _ => (tensorHom_comp_tensorHom _ _ _ _).symm
  have key : ∀ i j, (π i ⊗ₘ π' j) ≫ (ι i ⊗ₘ ι' j) ≫ θE.hom.app (Z ⊗ W) =
      (π i ⊗ₘ π' j) ≫ (ι i ⊗ₘ ι' j) ≫
        (β_ Z W).hom ≫ (β_ W Z).hom ≫ (θE.hom.app Z ⊗ₘ θE.hom.app W) := by
    intro i j
    have h1 := θE.hom.naturality (ι i ⊗ₘ ι' j)
    have h2 := θE.hom.naturality (ι i)
    have h3 := θE.hom.naturality (ι' j)
    dsimp only [Functor.id_obj, Functor.id_map] at h1 h2 h3
    rw [h1, app_tensor_map_prod hC hD hb hθ]
    simp only [Category.assoc, braiding_naturality_assoc, tensorHom_comp_tensorHom, h2, h3]
  calc θE.hom.app (Z ⊗ W) = 𝟙 (Z ⊗ W) ≫ θE.hom.app (Z ⊗ W) := (Category.id_comp _).symm
    _ = 𝟙 (Z ⊗ W) ≫ (β_ Z W).hom ≫ (β_ W Z).hom ≫ (θE.hom.app Z ⊗ₘ θE.hom.app W) := by
        rw [hid]
        simp only [Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j
    _ = _ := Category.id_comp _

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [Preadditive E] [Linear k E]
  [BraidedCategory E] in
/-- The ribbon axiom for `θE` at an object in the image of `T`. -/
theorem rightAdjointMate_app_map_prod [T.Monoidal] (hC : IsRibbon θ) (hD : IsRibbon θ')
    (hθ : IsProdTwist T θ θ' θE)
    (X : C) (Y : D) :
    rightAdjointMate (θE.hom.app (T.obj (X, Y))) = θE.hom.app ((T.obj (X, Y))ᘁ : E) := by
  let _ : ExactPairing (C := C × D) (X, Y) ((Xᘁ : C), (Yᘁ : D)) :=
    prodExactPairing X (Xᘁ : C) Y (Yᘁ : D)
  let _ : ExactPairing (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D))) :=
    CatLib.mapExactPairing T (X, Y) ((Xᘁ : C), (Yᘁ : D))
  apply rightAdjointMate_app_of_exactPairing θE (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D)))
  change θE.hom.app (T.obj ((Xᘁ : C), (Yᘁ : D))) ▷ T.obj (X, Y) ≫
      (μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D))) ≫ η T) =
    T.obj ((Xᘁ : C), (Yᘁ : D)) ◁ θE.hom.app (T.obj (X, Y)) ≫
      (μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D))) ≫ η T)
  have hl : T.map (Prod.mkHom (θ.hom.app (Xᘁ : C)) (θ'.hom.app (Yᘁ : D))) ▷ T.obj (X, Y) ≫
      μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) = μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom (θ.hom.app (Xᘁ : C) ▷ X) (θ'.hom.app (Yᘁ : D) ▷ Y)) :=
    μ_natural_left (F := T) (Prod.mkHom (θ.hom.app (Xᘁ : C)) (θ'.hom.app (Yᘁ : D))) (X, Y)
  have hr : T.obj ((Xᘁ : C), (Yᘁ : D)) ◁ T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)) ≫
      μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) = μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom ((Xᘁ : C) ◁ θ.hom.app X) ((Yᘁ : D) ◁ θ'.hom.app Y)) :=
    μ_natural_right (F := T) ((Xᘁ : C), (Yᘁ : D)) (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))
  have he : Prod.mkHom (θ.hom.app (Xᘁ : C) ▷ X) (θ'.hom.app (Yᘁ : D) ▷ Y) ≫
        Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D)) =
      Prod.mkHom ((Xᘁ : C) ◁ θ.hom.app X) ((Yᘁ : D) ◁ θ'.hom.app Y) ≫
        Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D)) :=
    Prod.ext (hC.whiskerRight_app_comp_evaluation X (Xᘁ : C))
      (hD.whiskerRight_app_comp_evaluation Y (Yᘁ : D))
  rw [hθ X Y, hθ (Xᘁ : C) (Yᘁ : D), reassoc_of% hl, reassoc_of% hr, ← T.map_comp_assoc,
    ← T.map_comp_assoc, he]

/-- **Ribbon structure of a Deligne product.**  Let `θ` and `θ'` be ribbon structures on
braided categories `C` and `D` with duals, and let a monoidal functor `T : C × D ⥤ E` exhibit
`E` as their Deligne product, compatibly with the braidings.  If the tensor product of `E` is
additive in each variable, an automorphism `θE` of the identity functor of `E` that is
`T (θ_X, θ'_Y)` at each object `T (X, Y)` is a ribbon structure. -/
theorem isRibbon_of_isDeligneProduct [MonoidalPreadditive E] [T.Monoidal] (hC : IsRibbon θ)
    (hD : IsRibbon θ') (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE) :
    IsRibbon θE := by
  refine ⟨isTwist_of_isDeligneProduct hC.1 hD.1 hT hb hθ, fun Z => ?_⟩
  obtain ⟨n, X, Y, π, ι, hZ⟩ := hT.exists_sum_comp_eq_id Z
  have hid : 𝟙 (Zᘁ : E) = ∑ i, rightAdjointMate (ι i) ≫ rightAdjointMate (π i) := by
    rw [← rightAdjointMate_id, ← hZ, rightAdjointMate_sum]
    exact Finset.sum_congr rfl fun i _ => comp_rightAdjointMate
  have key : ∀ i, rightAdjointMate (π i) ≫ rightAdjointMate (θE.hom.app Z) =
      rightAdjointMate (π i) ≫ θE.hom.app (Zᘁ : E) := by
    intro i
    have h1 := θE.hom.naturality (π i)
    have h2 := θE.hom.naturality (rightAdjointMate (π i))
    dsimp only [Functor.id_obj, Functor.id_map] at h1 h2
    rw [← comp_rightAdjointMate, ← h1, comp_rightAdjointMate,
      rightAdjointMate_app_map_prod hC hD hθ, h2]
  change rightAdjointMate (θE.hom.app Z) = θE.hom.app (Zᘁ : E)
  calc rightAdjointMate (θE.hom.app Z) = 𝟙 (Zᘁ : E) ≫ rightAdjointMate (θE.hom.app Z) :=
        (Category.id_comp _).symm
    _ = 𝟙 (Zᘁ : E) ≫ θE.hom.app (Zᘁ : E) := by
        rw [hid]
        simp only [Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (key i)
    _ = _ := Category.id_comp _

end Ribbon

section Premodular

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- **The Deligne product of two pre-modular categories is pre-modular.**  Let `C` and `D` be
pre-modular categories over an algebraically closed field, with twists `θ` and `θ'`, and let
a monoidal functor `T : C × D ⥤ E` exhibit the braided category with duals `E` as their
Deligne product, compatibly with the braidings and with an automorphism `θE` of the identity
functor of `E`.  Then `E` is pre-modular with twist `θE`. -/
theorem isPremodular_of_isDeligneProduct (hC : IsPremodular k θ) (hD : IsPremodular k θ')
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE) :
    IsPremodular k θE := by
  have := hC.1
  have := hD.1
  have hE : AdmitsFusion k E := hT.isFusion
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := E)
  exact ⟨hE, isRibbon_of_isDeligneProduct hC.2 hD.2 hT hb hθ⟩

end Premodular

end CatLib.TensorCategory
