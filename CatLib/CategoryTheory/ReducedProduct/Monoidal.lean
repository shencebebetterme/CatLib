/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:41:34 +08:00
-/
module

public import CatLib.CategoryTheory.ReducedProduct.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Monoidal structures on reduced products

The constraints are inherited pointwise. Only finitely many morphisms
occur in any coherence axiom, so we may choose representatives for all
of them at once.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace ReducedProduct
open Filter BraidedCategory

variable {ι : Type w} {U : Filter ι} {C : ι → Type u} [∀ i, Category.{v} (C i)]
    {X Y Z : ReducedProduct U C}
    [∀ i, MonoidalCategory (C i)]

instance monoidal : MonoidalCategory (ReducedProduct U C) where
  tensorObj X Y := ⟨fun i => X.obj i ⊗ Y.obj i⟩
  tensorUnit := ⟨fun i => 𝟙_ (C i)⟩
  whiskerLeft X := DepGerm.map fun i f => X.obj i ◁ f
  whiskerRight f Y := DepGerm.map (fun i g => g ▷ Y.obj i) f
  tensorHom := DepGerm.map₂ fun _ f g => f ⊗ₘ g
  associator X Y Z := iso fun i => α_ (X.obj i) (Y.obj i) (Z.obj i)
  leftUnitor X := iso fun i => λ_ (X.obj i)
  rightUnitor X := iso fun i => ρ_ (X.obj i)
  tensorHom_def := by
    intro _ _ _ _ f g
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    exact DepGerm.congr fun i => tensorHom_def (f i) (g i)
  id_tensorHom_id _ _ := DepGerm.congr fun _ => id_tensorHom_id _ _
  tensorHom_comp_tensorHom := by
    intro _ _ _ _ _ _ f g h k
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    induction h using DepGerm.induction with | _ h
    induction k using DepGerm.induction with | _ k
    exact DepGerm.congr fun i => tensorHom_comp_tensorHom (f i) (g i) (h i) (k i)
  whiskerLeft_id _ _ := DepGerm.congr fun _ => whiskerLeft_id _ _
  id_whiskerRight _ _ := DepGerm.congr fun _ => id_whiskerRight _ _
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    induction h using DepGerm.induction with | _ h
    exact DepGerm.congr fun i => associator_naturality (f i) (g i) (h i)
  leftUnitor_naturality := by
    intro _ _ f
    induction f using DepGerm.induction with | _ f
    exact DepGerm.congr fun i => leftUnitor_naturality (f i)
  rightUnitor_naturality := by
    intro _ _ f
    induction f using DepGerm.induction with | _ f
    exact DepGerm.congr fun i => rightUnitor_naturality (f i)
  pentagon _ _ _ _ := DepGerm.congr fun _ => pentagon _ _ _ _
  triangle _ _ := DepGerm.congr fun _ => triangle _ _

instance braided [∀ i, BraidedCategory (C i)] : BraidedCategory (ReducedProduct U C) where
  braiding X Y := iso fun i => β_ (X.obj i) (Y.obj i)
  braiding_naturality_right := by
    intro X _ _ f
    induction f using DepGerm.induction with | _ f
    exact DepGerm.congr fun i => braiding_naturality_right (X.obj i) (f i)
  braiding_naturality_left := by
    intro _ _ f Z
    induction f using DepGerm.induction with | _ f
    exact DepGerm.congr fun i => braiding_naturality_left (f i) (Z.obj i)
  hexagon_forward _ _ _ := DepGerm.congr fun _ => hexagon_forward _ _ _
  hexagon_reverse _ _ _ := DepGerm.congr fun _ => hexagon_reverse _ _ _

instance symmetric [∀ i, SymmetricCategory (C i)] : SymmetricCategory (ReducedProduct U C) where
  symmetry _ _ := DepGerm.congr fun _ => SymmetricCategory.symmetry _ _

variable [∀ i, Preadditive (C i)] [∀ i, MonoidalPreadditive (C i)]

instance monoidalPreadditive : MonoidalPreadditive (ReducedProduct U C) where
  whiskerLeft_zero := DepGerm.congr fun _ => MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := DepGerm.congr fun _ => MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := by
    intro _ _ _ f g
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    exact DepGerm.congr fun i => MonoidalPreadditive.whiskerLeft_add (f i) (g i)
  add_whiskerRight := by
    intro _ _ _ f g
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    exact DepGerm.congr fun i => MonoidalPreadditive.add_whiskerRight (f i) (g i)

instance monoidalLinear (k : Type*) [CommRing k] [∀ i, Linear k (C i)]
    [∀ i, MonoidalLinear k (C i)] : MonoidalLinear k (ReducedProduct U C) where
  whiskerLeft_smul := by
    intro X _ _ r f
    induction f using DepGerm.induction with | _ f
    exact DepGerm.congr fun i => MonoidalLinear.whiskerLeft_smul (X.obj i) r (f i)
  smul_whiskerRight := by
    intro r _ _ f X
    induction f using DepGerm.induction with | _ f
    exact DepGerm.congr fun i => MonoidalLinear.smul_whiskerRight r (f i) (X.obj i)

omit [∀ i, MonoidalPreadditive (C i)] in
/-- A family of nonzero units stays nonzero over any proper filter. -/
theorem nonzero [U.NeBot] (h : ∀ i, ¬ IsZero (𝟙_ (C i))) :
    ¬ IsZero (𝟙_ (ReducedProduct U C)) := by
  intro z
  have q : ∀ᶠ i in U, 𝟙 (𝟙_ (C i)) = 0 := DepGerm.mk_eq.mp
    ((IsZero.iff_id_eq_zero _).mp z)
  obtain ⟨i,e⟩ := q.exists
  exact h i ((IsZero.iff_id_eq_zero _).mpr e)

end ReducedProduct
end CatLib
