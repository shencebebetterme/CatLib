/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:17:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterComparison
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import CatLib.FusionCategory.Center.Sections

/-! # Recognizing the regular pair of central actions

If the positive action induces an equivalence and the underlying actions
agree monoidally, centrality forces the negative crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    [BraidedCategory A] (F G : A ⥤ Center B) [F.Monoidal] [G.Braided]
local notation "K" => G ⋙ Center.forget B
local notation "L" => reverseBraided (A := A)
local notation "R" => Center.ofBraided A

private theorem tensor_forget {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] (H : A ⥤ Center B) [H.Monoidal] (X Y : A) :
    μ (H ⋙ Center.forget B) X Y = (μ H X Y).f := id_comp _

private theorem crossing (X Y : A) :
    μ (K) X Y ≫ (K).map (β_ X Y).hom =
      ((G.obj X).2.β ((K).obj Y)).hom ≫ μ (K) Y X := by
  rw [tensor_forget, tensor_forget]
  exact congrArg (fun f => f.f) (Functor.LaxBraided.braided (F := G) X Y)

private theorem negative (X Y : A) :
    μ (K) X Y ≫ (K).map (β_ Y X).inv =
      ((G.obj Y).2.β ((K).obj X)).inv ≫ μ (K) Y X := by
  apply (cancel_mono ((K).map (β_ Y X).hom)).mp
  rw [assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, comp_id, assoc,
    crossing, Iso.inv_hom_id_assoc]

variable [(G ⋙ Center.forget B).IsEquivalence]

/-- In a braided functor lifting a monoidal equivalence the crossings
are necessarily those of the positive section. -/
theorem regularPositive : MonoidallyIsomorphic G ((R) ⋙ mapEquivalence (K)) := by
  refine compareOver (K) (R) G (Iso.refl _) ?_ ?_
  · intro X Y
    change (μ G X Y).f ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (K) X Y ≫ (K).map (𝟙 _)
    rw [tensor_forget, CategoryTheory.Functor.map_id, comp_id, id_tensorHom_id, id_comp, comp_id]
  intro X Y
  change 𝟙 _ ▷ (K).obj Y ≫ μ (K) X Y ≫ (K).map (β_ X Y).hom =
    _ ≫ (K).obj Y ◁ 𝟙 _ ≫ μ (K) Y X
  rw [id_whiskerRight, whiskerLeft_id, id_comp, id_comp, crossing]

/-- Its centralizing companion is forced to lift the negative section. -/
theorem regularNegative (i : F ⋙ Center.forget B ≅ K) [i.hom.IsMonoidal]
    (c : ∀ X Y, Centralizes (F.obj X) (G.obj Y)) :
    MonoidallyIsomorphic F ((L) ⋙ mapEquivalence (K)) := by
  refine compareOver (K) (L) F i ?_ ?_
  · intro X Y
    change _ = _ ≫ μ (K) X Y ≫ (K).map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, comp_id, ← tensor_forget]
    exact NatTrans.IsMonoidal.tensor (τ := i.hom) X Y
  intro X Y
  change i.hom.app X ▷ (K).obj Y ≫ μ (K) X Y ≫ (K).map (β_ Y X).inv =
    _ ≫ _ ≫ μ (K) Y X
  rw [negative, ← assoc, ← assoc]
  apply congrArg (fun f => f ≫ μ (K) Y X)
  apply (cancel_mono ((G.obj Y).2.β ((K).obj X)).hom).mp
  have h : ((F.obj X).2.β ((K).obj Y)).hom ≫ ((G.obj Y).2.β (F.obj X).1).hom =
    𝟙 _ := congrArg (fun f => f.f) (c X Y)
  erw [assoc, Iso.inv_hom_id, comp_id, assoc, (G.obj Y).2.naturality, ← assoc, h, id_comp]
  rfl

/-- Two centralizing lifts of the same equivalence give the regular pair. -/
theorem regularPair (i : F ⋙ Center.forget B ≅ K) [i.hom.IsMonoidal]
    (c : ∀ X Y, Centralizes (F.obj X) (G.obj Y)) :
    MonoidallyIsomorphic (F.prod G ⋙ tensor (Center B))
      (((L).prod (R) ⋙ tensor (Center A)) ⋙ mapEquivalence (K)) :=
  MonoidallyIsomorphic.comparePairs (mapEquivalence (K))
    (regularNegative F G i c) (regularPositive G)

end CatLib.FusionCenter
