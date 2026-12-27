/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:56:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitSections
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Recovering both tensor functors from multiplication on pairs -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidallyIsomorphic
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  (F : A ⥤ C) (G : B ⥤ C) [F.Monoidal] [G.Monoidal]

private theorem unit_tensor (X : A ⥤ C) [X.Monoidal] :
    (λ_ (𝟙_ C)).hom ≫ ε X =
      (ε X ⊗ₘ ε X) ≫ μ X (𝟙_ A) (𝟙_ A) ≫ X.map (λ_ (𝟙_ A)).hom := by
  rw [ε_tensorHom_comp_μ_assoc]
  simp

theorem prod_left : MonoidallyIsomorphic (F ⋙ Prod.sectL C (𝟙_ C))
    (Prod.sectL A (𝟙_ B) ⋙ F.prod G) := by
  let i : F ⋙ Prod.sectL C (𝟙_ C) ≅ Prod.sectL A (𝟙_ B) ⋙ F.prod G :=
    NatIso.ofComponents (fun X => (Iso.refl (F.obj X)).prod (εIso G)) fun f => by
      apply Prod.ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · change 𝟙 _ ≫ ε G = ε G ≫ G.map (𝟙 _)
        simp
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
  apply Prod.ext
  · change (𝟙 _ ≫ μ F X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F X Y ≫ F.map (𝟙 _)
    simp
  · change ((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ≫ ε G = _
    rw [Category.comp_id]
    exact unit_tensor G

theorem prod_right : MonoidallyIsomorphic (G ⋙ Prod.sectR (𝟙_ C) C)
    (Prod.sectR (𝟙_ A) B ⋙ F.prod G) := by
  let i : G ⋙ Prod.sectR (𝟙_ C) C ≅ Prod.sectR (𝟙_ A) B ⋙ F.prod G :=
    NatIso.ofComponents (fun X => (εIso F).prod (Iso.refl (G.obj X))) fun f => by
      apply Prod.ext
      · change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 _)
        simp
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
  apply Prod.ext
  · change ((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ≫ ε F = _
    rw [Category.comp_id]
    exact unit_tensor F
  · change (𝟙 _ ≫ μ G X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ G X Y ≫ G.map (𝟙 _)
    simp

variable [BraidedCategory C]

theorem pair_left : MonoidallyIsomorphic (Prod.sectL A (𝟙_ B) ⋙ F.prod G ⋙ tensor C) F := by
  have h : MonoidallyIsomorphic (Prod.sectL C (𝟙_ C) ⋙ tensor C) (𝟭 C) := by
    let i : Prod.sectL C (𝟙_ C) ⋙ tensor C ≅ 𝟭 C := NatIso.ofComponents
      (fun X => ρ_ X) fun f => by
        change (f ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ f
        rw [tensorHom_id,rightUnitor_naturality]
    refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
    change (tensorμ X (𝟙_ C) Y (𝟙_ C) ≫ (𝟙 _ ⊗ₘ (λ_ (𝟙_ C)).hom)) ≫
      (ρ_ (X ⊗ Y)).hom = ((ρ_ X).hom ⊗ₘ (ρ_ Y).hom) ≫ 𝟙 _
    rw [Category.comp_id,Category.assoc,id_tensorHom,rightUnitor_monoidal]
  exact (assoc _ _ _).symm.trans <| ((prod_left F G).symm.whiskerRight _).trans <|
    (assoc _ _ _).trans <| (h.whiskerLeft F).trans (rightUnitor F)

theorem pair_right : MonoidallyIsomorphic (Prod.sectR (𝟙_ A) B ⋙ F.prod G ⋙ tensor C) G := by
  have h : MonoidallyIsomorphic (Prod.sectR (𝟙_ C) C ⋙ tensor C) (𝟭 C) := by
    let i : Prod.sectR (𝟙_ C) C ⋙ tensor C ≅ 𝟭 C := NatIso.ofComponents
      (fun X => λ_ X) fun f => by
        change (𝟙 _ ⊗ₘ f) ≫ (λ_ _).hom = (λ_ _).hom ≫ f
        rw [id_tensorHom,leftUnitor_naturality]
    refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
    change (tensorμ (𝟙_ C) X (𝟙_ C) Y ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 _)) ≫
      (λ_ (X ⊗ Y)).hom = ((λ_ X).hom ⊗ₘ (λ_ Y).hom) ≫ 𝟙 _
    rw [Category.comp_id,Category.assoc,tensorHom_id,leftUnitor_monoidal]
  exact (assoc _ _ _).symm.trans <| ((prod_right F G).symm.whiskerRight _).trans <|
    (assoc _ _ _).trans <| (h.whiskerLeft G).trans (rightUnitor G)


/-- The natural comparison between multiplying after a tensor functor
and applying it after multiplication. -/
def tensorComparison {D : Type*} [Category* D] [MonoidalCategory D]
    (H : C ⥤ D) [H.Monoidal] : H.prod H ⋙ tensor D ≅ tensor C ⋙ H :=
  NatIso.ofComponents (fun X => μIso H X.1 X.2) (fun f => μ_natural H f.1 f.2)

theorem tensorComparison_isMonoidal {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] (H : C ⥤ D) [H.Braided] : (tensorComparison H).hom.IsMonoidal := by
  refine isMonoidal_of_tensor _ fun X Y => ?_
  change (tensorμ _ _ _ _ ≫ (μ H X.1 Y.1 ⊗ₘ μ H X.2 Y.2)) ≫ μ H _ _ =
    (μ H X.1 X.2 ⊗ₘ μ H Y.1 Y.2) ≫ μ H _ _ ≫ H.map (tensorμ _ _ _ _)
  rw [Category.assoc,tensorμ_comp_μ_tensorHom_μ_comp_μ]

/-- The tensorator of a braided functor gives a monoidal comparison
between the multiplication functors. -/
theorem tensor_comp {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (H : C ⥤ D) [H.Braided] :
    MonoidallyIsomorphic (H.prod H ⋙ tensor D) (tensor C ⋙ H) :=
  ⟨tensorComparison H, tensorComparison_isMonoidal H⟩

omit [BraidedCategory C] in
theorem prod {F' : A ⥤ C} {G' : B ⥤ C} [F'.Monoidal] [G'.Monoidal]
    (a : MonoidallyIsomorphic F F') (b : MonoidallyIsomorphic G G') :
    MonoidallyIsomorphic (F.prod G) (F'.prod G') := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨NatIso.prod i j,isMonoidal_of_tensor _ fun X Y => ?_⟩
  apply Prod.ext
  · exact hi.tensor X.1 Y.1
  · exact hj.tensor X.2 Y.2

theorem pair_comp (H : C ⥤ C) [H.Braided]
    (a : MonoidallyIsomorphic (F ⋙ H) F) (b : MonoidallyIsomorphic (G ⋙ H) G) :
    MonoidallyIsomorphic ((F.prod G ⋙ tensor C) ⋙ H) (F.prod G ⋙ tensor C) := by
  exact (assoc _ _ _).trans <| ((tensor_comp H).symm.whiskerLeft _).trans <|
    (assoc _ _ _).symm.trans ((prod _ _ a b).whiskerRight (tensor C))

end CatLib.MonoidallyIsomorphic
