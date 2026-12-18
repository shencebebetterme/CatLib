/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:21:37 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Rotation
public import CatLib.TensorCategory.Classification

/-! # Tensor powers and transport of the rotation operator -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

/-- Append one letter to the right of a right-associated word. -/
def append (X : C) : ∀ n, tensorPowerObject X n ⊗ X ≅ tensorPowerObject X (n+1)
  | 0 => (λ_ X) ≪≫ (ρ_ X).symm
  | n+1 => (α_ X (tensorPowerObject X n) X) ≪≫ whiskerLeftIso X (append X n)

variable (F : C ⥤ D) [F.Monoidal]

def wordIso (X : C) : ∀ n, tensorPowerObject (F.obj X) n ≅ F.obj (tensorPowerObject X n)
  | 0 => εIso F
  | n+1 => whiskerLeftIso (F.obj X) (wordIso X n) ≪≫ μIso F X (tensorPowerObject X n)

omit [RightRigidCategory C] [RightRigidCategory D] in
theorem word_append (X : C) (n : ℕ) :
    (append (F.obj X) n).hom ≫ (wordIso F X (n+1)).hom =
      (wordIso F X n).hom ▷ F.obj X ≫ μ F _ X ≫ F.map (append X n).hom := by
  induction n with
  | zero =>
    change ((λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv) ≫ F.obj X ◁ ε F ≫ μ F X (𝟙_ C) =
      ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map ((λ_ X).hom ≫ (ρ_ X).inv)
    rw [assoc, right_unitality_inv, F.map_comp, ← assoc (μ F _ _), ← assoc,
      ← Functor.LaxMonoidal.left_unitality F]
  | succ n ih =>
    let T := tensorPowerObject X n
    let W := tensorPowerObject (F.obj X) n
    let u := (wordIso F X n).hom
    change ((α_ (F.obj X) W (F.obj X)).hom ≫ F.obj X ◁ (append (F.obj X) n).hom) ≫
      F.obj X ◁ (wordIso F X (n+1)).hom ≫ μ F X _ =
      (F.obj X ◁ u ≫ μ F X T) ▷ F.obj X ≫ μ F (X ⊗ T) X ≫
        F.map ((α_ X T X).hom ≫ X ◁ (append X n).hom)
    rw [assoc, ← whiskerLeft_comp_assoc, ih, F.map_comp, comp_whiskerRight,
      assoc, Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right,
      associator_naturality_middle_assoc, whiskerLeft_comp, whiskerLeft_comp, assoc, assoc]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- One step of the FS operator on a positive-length word. -/
def step (V : PivotalPair C) (n : ℕ) :
    (𝟙_ C ⟶ tensorPowerObject V.obj (n+1)) ≃ₗ[k] (𝟙_ C ⟶ tensorPowerObject V.obj (n+1)) :=
  (rotate k V (tensorPowerObject V.obj n)).trans
    (Linear.homCongr k (Iso.refl _) (append V.obj n))

theorem step_apply (V : PivotalPair C) (n : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject V.obj (n+1)) :
    step k V n f = rotate k V (tensorPowerObject V.obj n) f ≫ (append V.obj n).hom := by
  change (𝟙 _ ≫ _) ≫ _ = _
  rw [id_comp]
  rfl

def wordMap (X : C) (n : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject X n) :
    𝟙_ D ⟶ tensorPowerObject (F.obj X) n :=
  ε F ≫ F.map f ≫ (wordIso F X n).inv

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Theorem 5.2, with the unit as the empty word. -/
theorem step_map (V : PivotalPair C) (n : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject V.obj (n+1)) :
    step k (image F V) n (wordMap F V.obj (n+1) f) =
      wordMap F V.obj (n+1) (step k V n f) := by
  rw [step_apply,step_apply]
  let X := V.obj
  let Y := tensorPowerObject X n
  let i := wordIso F X n
  change rotate k (image F V) (tensorPowerObject (F.obj X) n)
    (ε F ≫ F.map f ≫ δ F X Y ≫ F.obj X ◁ i.inv) ≫ (append (F.obj X) n).hom = _
  rw [← assoc (F.map f), ← assoc]
  erw [rotate_natural k (image F V) _ i.inv, rotate_map k F V f]
  apply (cancel_mono (wordIso F X (n+1)).hom).mp
  simp only [wordMap, F.map_comp, assoc,i,X,image,Iso.inv_hom_id,comp_id]
  rw [word_append, ← comp_whiskerRight_assoc]
  simp only [Iso.inv_hom_id,id_whiskerRight,id_comp,δ_μ_assoc]


end CatLib.FusionCenter.PivotalPair
