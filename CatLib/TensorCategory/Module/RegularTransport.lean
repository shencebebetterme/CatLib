/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:29:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularReassociation

/-!
# Transport of evaluation at the regular unit

A comparison of pairings commuting with the right lineator identifies their
evaluations at the unit. If the comparison also respects reassociation,
the identification respects the tensorators of the evaluation functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] {T : BalancedBifunctor A A A A} {S : BalancedBifunctor B B B B}
    (t : T.OuterActions A A) (s : S.OuterActions B B)

local notation "E" => T.atUnit
local notation "H" => S.atUnit
local infixr:68 " ⋆ " => fun X Y => T.toFunctor.obj (X,Y)
local infixr:68 " ◆ " => fun X Y => S.toFunctor.obj (X,Y)

/-- The part of a product comparison used at the regular bimodule. -/
structure RegularMap where
  app (X Y : A) : e.obj (X ⋆ Y) ≅ e.obj X ◆ e.obj Y
  natural {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') :
    e.map (T.toFunctor.map (f ×ₘ g)) ≫ (app X' Y').hom =
      (app X Y).hom ≫ S.toFunctor.map (e.map f ×ₘ e.map g)
  right (X Y Z : A) :
    μ e (X ⋆ Y) Z ≫ e.map (t.rightIso X Y Z).hom ≫ (app X (Y ⊗ Z)).hom =
      (app X Y).hom ▷ e.obj Z ≫ (s.rightIso (e.obj X) (e.obj Y) (e.obj Z)).hom ≫
        (S.second (e.obj X)).map (μ e Y Z)

namespace RegularMap
variable {e t s} (j : RegularMap e t s)

@[reassoc] theorem second (X : A) {Y Z : A} (g : Y ⟶ Z) :
    e.map ((T.second X).map g) ≫ (j.app X Z).hom =
      (j.app X Y).hom ≫ (S.second (e.obj X)).map (e.map g) := by
  have h := j.natural (𝟙 X) g
  rw [e.map_id] at h
  exact h

/-- Evaluate the comparison at the unit of the source and remove the unit comparison. -/
def atUnitIso : E ⋙ e ≅ e ⋙ H :=
  NatIso.ofComponents (fun X => j.app X (𝟙_ A) ≪≫ (S.second (e.obj X)).mapIso (εIso e).symm)
    (by
      intro X Y f
      have h := j.natural f (𝟙 (𝟙_ A))
      rw [e.map_id] at h
      change e.map (T.toFunctor.map (f ×ₘ 𝟙 _)) ≫
        (j.app Y _).hom ≫ S.toFunctor.map (𝟙 _ ×ₘ (εIso e).inv) =
          ((j.app X _).hom ≫ S.toFunctor.map (𝟙 _ ×ₘ (εIso e).inv)) ≫
            S.toFunctor.map (e.map f ×ₘ 𝟙 _)
      rw [reassoc_of% h,Category.assoc]
      simp [← S.toFunctor.map_comp])

@[reassoc] theorem evaluation (X Y : A) :
    μ e ((E).obj X) Y ≫ e.map (t.evaluation X Y).hom ≫ (j.app X Y).hom =
      j.atUnitIso.hom.app X ▷ e.obj Y ≫ (s.evaluation (e.obj X) (e.obj Y)).hom := by
  let L := S.second (e.obj X)
  have n : L.map (εIso e).inv ▷ e.obj Y ≫ (s.rightIso (e.obj X) (𝟙_ B) (e.obj Y)).hom =
      (s.rightIso (e.obj X) (e.obj (𝟙_ A)) (e.obj Y)).hom ≫ L.map ((εIso e).inv ▷ e.obj Y) := by
    let := s.rightLinear (e.obj X)
    exact Functor.LaxRightLinear.μᵣ_naturality_left L (εIso e).inv (e.obj Y)
  change _ ≫ e.map ((t.rightIso X (𝟙_ A) Y).hom ≫ (T.second X).map (λ_ Y).hom) ≫ _ =
    ((j.app X (𝟙_ A)).hom ≫ L.map (εIso e).inv) ▷ e.obj Y ≫
      (s.rightIso (e.obj X) (𝟙_ B) (e.obj Y)).hom ≫ L.map (λ_ (e.obj Y)).hom
  erw [e.map_comp,Category.assoc,j.second,reassoc_of% j.right,comp_whiskerRight,Category.assoc,
    reassoc_of% n,← L.map_comp]
  erw [← L.map_comp, Functor.LaxMonoidal.left_unitality]
  simp only [εIso_inv, ← comp_whiskerRight_assoc, η_ε, id_whiskerRight, Category.id_comp]

variable (a : T.tripleLeft T ≅ T.tripleRight T) (b : S.tripleLeft S ≅ S.tripleRight S)

/-- The comparison commutes with the specified reassociations. -/
def Intertwines : Prop :=
  ∀ X Y Z : A, e.map (a.hom.app (X,Y,Z)) ≫ (j.app X (Y ⋆ Z)).hom ≫
      (S.second (e.obj X)).map (j.app Y Z).hom =
    (j.app (X ⋆ Y) Z).hom ≫ (S.first (e.obj Z)).map (j.app X Y).hom ≫
      b.hom.app (e.obj X,e.obj Y,e.obj Z)


variable {a b}

theorem assoc_atUnit (h : j.Intertwines a b) (X Y : A) :
    e.map (a.hom.app (X,Y,𝟙_ A)) ≫ (j.app X ((E).obj Y)).hom ≫
      (S.second (e.obj X)).map (j.atUnitIso.hom.app Y) =
    j.atUnitIso.hom.app (X ⋆ Y) ≫ (H).map (j.app X Y).hom ≫ b.hom.app (e.obj X,e.obj Y,𝟙_ B) := by
  let u := (εIso e).inv
  let f := (j.app X Y).hom
  have n : (S.second (e.obj (X ⋆ Y))).map u ≫ (H).map f =
      (S.first (e.obj (𝟙_ A))).map f ≫ (S.second (e.obj X ◆ e.obj Y)).map u := by
    change S.toFunctor.map (𝟙 _ ×ₘ u) ≫ S.toFunctor.map (f ×ₘ 𝟙 _) =
      S.toFunctor.map (f ×ₘ 𝟙 _) ≫ S.toFunctor.map (𝟙 _ ×ₘ u)
    simp [← S.toFunctor.map_comp]
  have z : (S.second (e.obj X ◆ e.obj Y)).map u ≫ b.hom.app (e.obj X,e.obj Y,𝟙_ B) =
      b.hom.app (e.obj X,e.obj Y,e.obj (𝟙_ A)) ≫
        (S.second (e.obj X)).map ((S.second (e.obj Y)).map u) := by
    have r := b.hom.naturality (𝟙 (e.obj X) ×ₘ 𝟙 (e.obj Y) ×ₘ u)
    change S.toFunctor.map (S.toFunctor.map (𝟙 _ ×ₘ 𝟙 _) ×ₘ u) ≫ _ = _ at r
    erw [S.toFunctor.map_id (e.obj X,e.obj Y)] at r
    exact r
  change _ ≫ _ ≫ (S.second (e.obj X)).map
      ((j.app Y (𝟙_ A)).hom ≫ (S.second (e.obj Y)).map u) =
    ((j.app (X ⋆ Y) (𝟙_ A)).hom ≫ (S.second (e.obj (X ⋆ Y))).map u) ≫ _ ≫ _
  erw [Category.assoc,reassoc_of% n,z,Functor.map_comp,reassoc_of% (h X Y (𝟙_ A))]

/-- The comparison at the unit is multiplicative. -/
theorem tensor (h : j.Intertwines a b) (X Y : A) :
    μ e ((E).obj X) ((E).obj Y) ≫ e.map (t.evaluationTensor a X Y).hom ≫
      j.atUnitIso.hom.app (X ⋆ Y) ≫ (H).map (j.app X Y).hom =
    (j.atUnitIso.hom.app X ⊗ₘ j.atUnitIso.hom.app Y) ≫
      (s.evaluationTensor b (e.obj X) (e.obj Y)).hom := by
  apply (cancel_mono (b.hom.app (e.obj X,e.obj Y,𝟙_ B))).mp
  simp only [Category.assoc]
  erw [← j.assoc_atUnit h, ← e.map_comp_assoc, t.evaluationTensor_α,
    j.evaluation_assoc, s.evaluationTensor_α, tensorHom_def, Category.assoc]
  have r := s.evaluation_natural (𝟙 (e.obj X)) (j.atUnitIso.hom.app Y)
  rw [CategoryTheory.Functor.map_id,id_tensorHom] at r
  erw [Category.assoc (j.atUnitIso.hom.app X ▷ _),r]
  simp only [OuterActions.evaluation, Iso.trans_hom, Category.assoc]
  rfl

end RegularMap
end CatLib.BalancedBifunctor
