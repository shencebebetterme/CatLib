/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 10:04:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.IntertwiningSquare
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Transporting tensor structure through a cancellable factor

If a functor crosses an object to give a known oplax monoidal functor,
its proposed unit and tensor isomorphisms need only respect the crossing.
All the coherence identities follow by cancelling the common factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.FactorTransport.Intertwines
open CategoryTheory MonoidalCategory Category FactorTrees Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

section
variable {A B X U : D} [(tensorRight X).Faithful] [(tensorRight X).Full]
  (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ U)

/-- Two crossings with the same output determine an isomorphism of inputs. -/
def comparison : A ≅ B :=
  (tensorRight X).preimageIso (s ≪≫ t.symm)

theorem comparison_square : Intertwines s t (comparison s t).hom (𝟙 _) := by
  unfold Intertwines comparison
  change (tensorRight X).map ((tensorRight X).preimage (s ≪≫ t.symm).hom) ≫ _ = _
  rw [Functor.map_preimage,Iso.trans_hom,Iso.symm_hom,assoc,Iso.inv_hom_id,
    whiskerLeft_id]

end

def crossingCore (F U : C ⥤ D) [U.OplaxMonoidal] (m : D) [(tensorRight m).Faithful]
    (s : ∀ X, F.obj X ⊗ m ≅ m ⊗ U.obj X)
    (n : ∀ {X Y : C} (f : X ⟶ Y), Intertwines (s X) (s Y) (F.map f) (U.map f))
    (u : F.obj (𝟙_ C) ≅ 𝟙_ D) (t : ∀ X Y : C, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (i : Intertwines (s (𝟙_ C)) (unit m) u.hom (η U))
    (j : ∀ X Y, Intertwines (s (X ⊗ Y)) (stack (s X) (s Y)) (t X Y).hom (δ U X Y)) :
    F.CoreMonoidal := by
  refine Functor.CoreMonoidal.mk' u.symm (fun X Y => (t X Y).symm) ?_ ?_ ?_ ?_ ?_
  · intro X Y f Z
    exact determined ((j X Z).comp ((n f).whiskerR (s Z)))
      ((n (f ▷ Z)).comp (j Y Z)) (δ_natural_left U f Z)
  · intro X Y Z f
    exact determined ((j Z X).comp ((n f).whiskerL (s Z)))
      ((n (Z ◁ f)).comp (j Z Y)) (δ_natural_right U Z f)
  · intro X Y Z
    exact determined
      ((j (X ⊗ Y) Z).comp (((j X Y).whiskerR (s Z)).comp (associator _ _ _)))
      ((n (α_ X Y Z).hom).comp ((j X (Y ⊗ Z)).comp ((j Y Z).whiskerL (s X))))
      (oplax_associativity U X Y Z)
  · intro X
    exact determined (left_unit (s X))
      ((n (λ_ X).inv).comp ((j (𝟙_ C) X).comp (i.whiskerR (s X))))
      (oplax_left_unitality U X)
  · intro X
    exact determined (right_unit (s X))
      ((n (ρ_ X).inv).comp ((j X (𝟙_ C)).comp (i.whiskerL (s X))))
      (oplax_right_unitality U X)

end CatLib.FactorTransport.Intertwines
