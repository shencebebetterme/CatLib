/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:16:25 +08:00
-/
module

public import CatLib.CategoryTheory.RetractGenerators
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal coherence on retract generators

For a natural family of tensorators, all three monoidal functor
identities and the tensor square of a natural transformation can be
checked on generators up to retracts. No linearity or rigidity is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.GeneratesByRetracts
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {I C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {J : I → C} (d : GeneratesByRetracts J) (F : C ⥤ D)
    (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (t : F.prod F ⋙ tensor D ≅ tensor C ⋙ F)

local notation "m" X:max Y:max => t.hom.app (X,Y)

@[reassoc] theorem tensorator_nat {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ m X' Y' = m X Y ≫ F.map (f ⊗ₘ g) :=
  t.hom.naturality (f ×ₘ g)

def leftAssoc : F.prod (F.prod F) ⋙ leftAssocTensor D ⟶ rightAssocTensor C ⋙ F where
  app p := (m p.1 p.2.1) ▷ F.obj p.2.2 ≫ m (p.1 ⊗ p.2.1) p.2.2 ≫ F.map (α_ _ _ _).hom
  naturality p q f := by
    dsimp only [Functor.comp_map, Functor.prod_map, leftAssocTensor_map, rightAssocTensor_map]
    erw [tensorHom_comp_whiskerRight_assoc, tensorator_nat, ← whiskerRight_comp_tensorHom_assoc,
      tensorator_nat_assoc, ← Functor.map_comp, associator_naturality, Functor.map_comp]
    simp only [Category.assoc]
    rfl

def rightAssoc : F.prod (F.prod F) ⋙ leftAssocTensor D ⟶ rightAssocTensor C ⋙ F where
  app p := (α_ _ _ _).hom ≫ F.obj p.1 ◁ (m p.2.1 p.2.2) ≫ m p.1 (p.2.1 ⊗ p.2.2)
  naturality p q f := by
    dsimp only [Functor.comp_map, Functor.prod_map, leftAssocTensor_map, rightAssocTensor_map]
    erw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, tensorator_nat,
      ← whiskerLeft_comp_tensorHom_assoc, tensorator_nat]
    simp only [Category.assoc]
    rfl

def leftUnit : F ⋙ tensorUnitLeft D ⟶ F where
  app X := e.hom ▷ F.obj X ≫ m (𝟙_ C) X ≫ F.map (λ_ X).hom
  naturality X Y f := by
    change (𝟙_ D) ◁ F.map f ≫ _ = _
    rw [whisker_exchange_assoc]
    have h := tensorator_nat F t (𝟙 (𝟙_ C)) f
    rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
    erw [reassoc_of% h, ← Functor.map_comp, leftUnitor_naturality, Functor.map_comp]
    simp only [Category.assoc]

def rightUnit : F ⋙ tensorUnitRight D ⟶ F where
  app X := F.obj X ◁ e.hom ≫ m X (𝟙_ C) ≫ F.map (ρ_ X).hom
  naturality X Y f := by
    change F.map f ▷ (𝟙_ D) ≫ _ = _
    rw [← whisker_exchange_assoc]
    have h := tensorator_nat F t f (𝟙 (𝟙_ C))
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
    erw [reassoc_of% h, ← Functor.map_comp, rightUnitor_naturality, Functor.map_comp]
    simp only [Category.assoc]

include d in
/-- Construct a strong monoidal functor by checking the three coherence
laws only on the generating family. -/
def coreMonoidal
    (a : ∀ i j k, (m (J i) (J j)) ▷ F.obj (J k) ≫ m (J i ⊗ J j) (J k) ≫
      F.map (α_ (J i) (J j) (J k)).hom =
      (α_ (F.obj (J i)) (F.obj (J j)) (F.obj (J k))).hom ≫ F.obj (J i) ◁ (m (J j) (J k)) ≫
        m (J i) (J j ⊗ J k))
    (l : ∀ i, (λ_ (F.obj (J i))).hom = e.hom ▷ F.obj (J i) ≫
      m (𝟙_ C) (J i) ≫ F.map (λ_ (J i)).hom)
    (r : ∀ i, (ρ_ (F.obj (J i))).hom = F.obj (J i) ◁ e.hom ≫
      m (J i) (𝟙_ C) ≫ F.map (ρ_ (J i)).hom) : F.CoreMonoidal where
  εIso := e
  μIso X Y := t.app (X,Y)
  μIso_hom_natural_left f Y := by
    simpa only [CategoryTheory.Functor.map_id, tensorHom_id] using! tensorator_nat F t f (𝟙 Y)
  μIso_hom_natural_right X f := by
    simpa only [CategoryTheory.Functor.map_id, id_tensorHom] using! tensorator_nat F t (𝟙 X) f
  associativity X Y Z :=
    NatTrans.congr_app ((d.prod (d.prod d)).ext (α := leftAssoc F t) (β := rightAssoc F t)
      fun p => a p.1 p.2.1 p.2.2) (X,Y,Z)
  left_unitality X :=
    NatTrans.congr_app (d.ext (α := Functor.whiskerLeft F (leftUnitorNatIso D).hom)
      (β := leftUnit F e t) l) X
  right_unitality X :=
    NatTrans.congr_app (d.ext (α := Functor.whiskerLeft F (rightUnitorNatIso D).hom)
      (β := rightUnit F e t) r) X

variable {F} {H : C ⥤ D} [F.LaxMonoidal] [H.LaxMonoidal]

include d in
/-- It suffices to test the tensor square on pairs of generators. -/
theorem isMonoidal (α : F ⟶ H)
    (u : ε F ≫ α.app (𝟙_ C) = ε H)
    (a : ∀ i j, μ F (J i) (J j) ≫ α.app (J i ⊗ J j) =
       (α.app (J i) ⊗ₘ α.app (J j)) ≫ μ H (J i) (J j)) : α.IsMonoidal where
  unit := u
  tensor X Y := by
    let b : F.prod F ⋙ tensor D ⟶ tensor C ⋙ H := {
      app p := μ F p.1 p.2 ≫ α.app (p.1 ⊗ p.2)
      naturality p q f := by
        dsimp only [Functor.comp_map, Functor.prod_map, tensor_map]
        rw [μ_natural_assoc, α.naturality, Category.assoc] }
    let c : F.prod F ⋙ tensor D ⟶ tensor C ⋙ H := {
      app p := (α.app p.1 ⊗ₘ α.app p.2) ≫ μ H p.1 p.2
      naturality p q f := by
        dsimp only [Functor.comp_map, Functor.prod_map, tensor_map]
        erw [tensorHom_comp_tensorHom_assoc, α.naturality, α.naturality, ← tensorHom_comp_tensorHom_assoc,
          μ_natural, Category.assoc] }
    exact NatTrans.congr_app ((d.prod d).ext (α := b) (β := c) (fun p => a p.1 p.2)) (X,Y)

end CatLib.GeneratesByRetracts
