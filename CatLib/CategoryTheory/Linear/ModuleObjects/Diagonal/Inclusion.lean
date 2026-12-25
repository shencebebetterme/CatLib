/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:53:37 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Pull
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Functoriality
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Cosimplicial


/-! # Endomorphisms of restriction as a cosimplicial subalgebra
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k : Type*} [CommRing k]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {H : Type*} [Ring H] [Bialgebra k H]
open Coalgebra
variable {G : Type*} [Ring G] [Bialgebra k G] (C) (f : G →ₐc[k] H)
open CatLib.TensorNerve
variable {I J : Type*} [Preorder I] [Preorder J] [BoundedOrder I] [BoundedOrder J]

/-- Discard the intertwining proof on each component. -/
def inclusion (I : Type*) [Preorder I] [BoundedOrder I] :
    Cochains (pull C f) I →ₐ[k] Cochains (forget k H C) I where
  toFun s := End.of (CategoryTheory.Functor.whiskerRight s.asHom (forget k G C))
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

variable {C}

theorem inclusion_app (s : Cochains (pull C f) I) (X : Diagram (ModuleObjects k H C) I) :
    (inclusion C f I s).asHom.app X = hom (s.asHom.app X) := rfl

theorem inclusion_injective : Function.Injective (inclusion C f I) := by
  intro x y h
  apply cochain_ext
  intro X
  exact ext (NatTrans.congr_app (congrArg End.asHom h) X)

/-- It is enough to commute with the restricted action on the total interval. -/
theorem in_range (s : Cochains (forget k H C) I) :
    s ∈ (inclusion C f I).range ↔
      ∀ (X : Diagram (ModuleObjects k H C) I) (a : G),
        ((X.edge (bot_le : ⊥ ≤ ⊤)).ρ (f a)).asHom ≫ s.asHom.app X =
          s.asHom.app X ≫ ((X.edge (bot_le : ⊥ ≤ ⊤)).ρ (f a)).asHom := by
  constructor
  · rintro ⟨t,rfl⟩ X a
    exact comm (t.asHom.app X) a
  · intro h
    refine ⟨.of { app := fun X => ⟨s.asHom.app X,h X⟩, naturality := ?_ }, rfl⟩
    intro X Y v
    exact ext (s.asHom.naturality v)

section
omit [BoundedOrder I]

/-- On forgetting, the interval products before and after restriction agree. -/
def forgetPull (X : Diagram (ModuleObjects k H C) I) :
    Diagram.image (forget k G C) (Diagram.image (pull C f) X) ⟶
      Diagram.image (forget k H C) X where
  app _ := 𝟙 _
  unit i := by
    change (𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ hom (X.unit i).hom) ≫ 𝟙 _ = 𝟙 _ ≫ hom (X.unit i).hom
    rw [id_comp, comp_id]
    rfl
  mul a b := by
    change (𝟙 _ ≫ 𝟙 _ ≫ hom (X.mul a b).hom) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ hom (X.mul a b).hom
    rw [comp_id, id_tensorHom_id]
    rfl
end

theorem inclusion_act (g : I →o J) (s : Cochains (pull C f) I) :
    inclusion C f J (act g s) = act g (inclusion C f I s) := by
  apply cochain_ext
  intro X
  let a := (bot_le : ⊥ ≤ g ⊥)
  let b := g.monotone (bot_le : (⊥ : I) ≤ ⊤)
  let c := (le_top : g ⊤ ≤ ⊤)
  let v := s.asHom.app (X.restrict g)
  have e := Diagram.extend_natural a b c (forgetPull f X) (s := v.val) (t := v.val)
    ((id_comp _).trans (comp_id _).symm)
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ at e
  rw [id_comp, comp_id] at e
  exact (Diagram.map_extend (forget k G C) (Diagram.image (pull C f) X) a b c v).trans e.symm

section Identity
variable (k H C)

/-- In particular a cochain of the identity functor is an invariant
cochain of the forgetful functor. -/
abbrev invariant (I : Type*) [Preorder I] [BoundedOrder I] :
    Cochains (𝟭 (ModuleObjects k H C)) I →ₐ[k] Cochains (forget k H C) I :=
  inclusion C (BialgHom.id k H) I

theorem invariant_act (g : I →o J) (s : Cochains (𝟭 (ModuleObjects k H C)) I) :
    invariant k C H J (act g s) = act g (invariant k C H I s) :=
  inclusion_act (BialgHom.id k H) g s

end Identity

end CatLib.ModuleObjects.Diagonal
