/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:02:50 +08:00
-/
module

public import CatLib.FusionCategory.BraidedAutGroupoid

/-! # Evaluation of a monoidal functor into braided autoequivalences

Products act by composition with the rightmost functor applied first.
All coherence identities below are evaluated at a single object, so that
they can be rewritten directly inside a composite of morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAut
open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] (C : Type*) [Category* C] [BraidedFusionCategory k C]

/-- The endofunctor and natural transformation underlying a braided
autoequivalence and a morphism of such equivalences. -/
def forget : BraidedAut k C ⥤ C ⥤ C where
  obj F := (toLinear F).equiv.functor
  map f := natTrans f.unmop
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k C}

instance (F : BraidedAut k C) : ((forget k C).obj F).Braided :=
  (toLinear F).braided
instance (F : BraidedAut k C) : ((forget k C).obj F).Additive :=
  (toLinear F).additive
instance (F : BraidedAut k C) : ((forget k C).obj F).Linear k :=
  (toLinear F).linear
instance (F : BraidedAut k C) : ((forget k C).obj F).IsEquivalence :=
  inferInstanceAs (toLinear F).equiv.functor.IsEquivalence
instance {F G : BraidedAut k C} (f : F ⟶ G) : ((forget k C).map f).IsMonoidal :=
  f.unmop.iso.hom.hom.isMonoidal

instance : (forget k C).Faithful where
  map_injective h := Quiver.Hom.unmop_inj
    (BraidedEquivalenceGroupoid.hom_ext (fun X => NatTrans.congr_app h X))

variable {B : Type*} [Category* B] (E : B ⥤ BraidedAut k C)

/-- The action on the underlying category. -/
abbrev action : B ⥤ C ⥤ C := E ⋙ forget k C

instance (X : B) : ((action E).obj X).Braided :=
  inferInstanceAs ((forget k C).obj (E.obj X)).Braided
instance (X : B) : ((action E).obj X).Additive :=
  inferInstanceAs ((forget k C).obj (E.obj X)).Additive
instance (X : B) : ((action E).obj X).Linear k :=
  (toLinear (E.obj X)).linear
instance (X : B) : ((action E).obj X).IsEquivalence :=
  inferInstanceAs ((forget k C).obj (E.obj X)).IsEquivalence
instance {X Y : B} (f : X ⟶ Y) : ((action E).map f).IsMonoidal :=
  inferInstanceAs ((forget k C).map (E.map f)).IsMonoidal

variable [MonoidalCategory B] [E.Monoidal]
local notation "A" => action E

/-- The product comparison of the action. -/
def actionMul (X Y : B) : (A).obj Y ⋙ (A).obj X ≅ (A).obj (X ⊗ Y) :=
  (forget k C).mapIso (Functor.Monoidal.μIso E X Y)

/-- The unit comparison of the action. -/
def actionUnit : 𝟭 C ≅ (A).obj (𝟙_ B) :=
  (forget k C).mapIso (Functor.Monoidal.εIso E)

instance (X Y : B) : (actionMul E X Y).hom.IsMonoidal :=
  (Functor.LaxMonoidal.μ E X Y).unmop.iso.hom.hom.isMonoidal
instance : (actionUnit E).hom.IsMonoidal :=
  (Functor.LaxMonoidal.ε E).unmop.iso.hom.hom.isMonoidal

open Functor.LaxMonoidal

@[reassoc] theorem actionMul_natural_left {X X' : B} (f : X ⟶ X') (Y : B) (U : C) :
    ((A).map f).app (((A).obj Y).obj U) ≫ (actionMul E X' Y).hom.app U =
      (actionMul E X Y).hom.app U ≫ ((A).map (f ▷ Y)).app U :=
  NatTrans.congr_app (congrArg (forget k C).map (μ_natural_left E f Y)) U

@[reassoc] theorem actionMul_natural_right (X : B) {Y Y' : B} (g : Y ⟶ Y') (U : C) :
    ((A).obj X).map (((A).map g).app U) ≫ (actionMul E X Y').hom.app U =
      (actionMul E X Y).hom.app U ≫ ((A).map (X ◁ g)).app U :=
  NatTrans.congr_app (congrArg (forget k C).map (μ_natural_right E X g)) U

@[reassoc] theorem actionMul_natural {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (U : C) :
    ((A).obj X).map (((A).map g).app U) ≫ ((A).map f).app (((A).obj Y').obj U) ≫
      (actionMul E X' Y').hom.app U =
      (actionMul E X Y).hom.app U ≫ ((A).map (f ⊗ₘ g)).app U := by
  rw [← Category.assoc]
  exact NatTrans.congr_app (congrArg (forget k C).map (μ_natural E f g)) U

@[reassoc] theorem actionMul_assoc (X Y Z : B) (U : C) :
    (actionMul E X Y).hom.app (((A).obj Z).obj U) ≫
      (actionMul E (X ⊗ Y) Z).hom.app U ≫ ((A).map (α_ X Y Z).hom).app U =
    ((A).obj X).map ((actionMul E Y Z).hom.app U) ≫
      (actionMul E X (Y ⊗ Z)).hom.app U := by
  rw [← Category.id_comp (((A).obj X).map _ ≫ _)]
  exact NatTrans.congr_app (congrArg (forget k C).map (associativity E X Y Z)) U

@[reassoc] theorem action_leftUnit (X : B) (U : C) :
    (actionUnit E).hom.app (((A).obj X).obj U) ≫
      (actionMul E (𝟙_ B) X).hom.app U ≫ ((A).map (λ_ X).hom).app U = 𝟙 _ :=
  NatTrans.congr_app (congrArg (forget k C).map (left_unitality E X).symm) U

@[reassoc] theorem action_rightUnit (X : B) (U : C) :
    ((A).obj X).map ((actionUnit E).hom.app U) ≫
      (actionMul E X (𝟙_ B)).hom.app U ≫ ((A).map (ρ_ X).hom).app U = 𝟙 _ :=
  NatTrans.congr_app (congrArg (forget k C).map (right_unitality E X).symm) U

end CatLib.BraidedAut
