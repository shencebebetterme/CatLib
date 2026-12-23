/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:22:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Switch

/-! # The braided interchange for the switch of module sides -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Switch
open scoped MonObj ComonObj HopfObj
variable [BraidedCategory C] (A : C) [HopfObj A]
local notation "R" => Augmented.T (RightAlgebra.action A)
local notation "L" => Augmented.T (CentralBialg.realize (CentralBialg.ofBraided A))

theorem interchange (X Y U V : C) :
    (β_ (X ⊗ Y) (U ⊗ V)).hom =
      tensorμ X Y U V ≫ ((β_ X U).hom ⊗ₘ (β_ Y V).hom) ≫ tensorμ U X V Y := by
  rw [braiding_tensor_left_hom,braiding_tensor_right_hom,braiding_tensor_right_hom]
  simp only [tensorμ,MonoidalCategory.tensorHom_def',comp_whiskerRight,whiskerLeft_comp,assoc]
  monoidal

theorem shuffle (X Y U V : C) :
    ((β_ X Y).hom ⊗ₘ (β_ U V).hom) ≫
      (β_ (Y ⊗ X) (V ⊗ U)).hom ≫ tensorμ V U Y X =
    tensorμ X Y U V ≫ ((β_ X U).hom ⊗ₘ (β_ Y V).hom) ≫
      (β_ (U ⊗ X) (V ⊗ Y)).hom := by
  rw [braiding_naturality_assoc,interchange,interchange U X V Y]
  simp only [assoc]

theorem tensor (X Y : C) :
    (β_ X Y).hom ▷ A ≫ turn A (Y ⊗ X) ≫ Δ[A] ▷ (Y ⊗ X) ≫ tensorμ A A Y X =
    (X ⊗ Y) ◁ Δ[A] ≫ tensorμ X Y A A ≫ (turn A X ⊗ₘ turn A Y) ≫
      (β_ (A ⊗ X) (A ⊗ Y)).hom := by
  simp only [turn,assoc,← braiding_naturality_right_assoc]
  rw [← whiskerLeft_comp_assoc,HopfObj.antipode_comul,
    ← tensorHom_comp_tensorHom,assoc,← tensorμ_natural_right_assoc,
    ← braiding_naturality,whiskerLeft_comp,whiskerLeft_comp,assoc,assoc,
    ← whisker_exchange_assoc,← whisker_exchange_assoc,
    ← MonoidalCategory.tensorHom_def_assoc,shuffle]

open MonoidalOpposite
variable [IsIso 𝒮[A]]

def tensorIso (X Y : (L).Algebraᴹᵒᵖ) :
    (functor A).obj X ⊗ (functor A).obj Y ≅ (functor A).obj (X ⊗ Y) :=
  Monad.Algebra.isoMk (β_ X.unmop.A Y.unmop.A) (by
    let U := X.unmop.A
    let V := Y.unmop.A
    change (β_ U V).hom ▷ A ≫ turn A (V ⊗ U) ≫
        (Δ[A] ▷ (V ⊗ U) ≫ tensorμ A A V U) ≫ (Y.unmop.a ⊗ₘ X.unmop.a) =
      (Functor.OplaxMonoidal.δ (R).toFunctor U V ≫
        ((turn A U ≫ X.unmop.a) ⊗ₘ (turn A V ≫ Y.unmop.a))) ≫ (β_ U V).hom
    rw [RightAlgebra.action_tensor,← tensorHom_comp_tensorHom]
    simp only [assoc]
    erw [braiding_naturality X.unmop.a Y.unmop.a]
    simpa only [assoc] using! congrArg (· ≫ (Y.unmop.a ⊗ₘ X.unmop.a))
      (tensor A U V))

def oneIso : 𝟙_ (R).Algebra ≅ (functor A).obj (𝟙_ _) :=
  Monad.Algebra.isoMk (Iso.refl (𝟙_ C)) (by
    change (𝟙 (𝟙_ C)) ▷ A ≫ turn A (𝟙_ C) ≫ ε[A] ▷ (𝟙_ C) ≫ (λ_ _).hom =
      ((𝟙_ C) ◁ ε[A] ≫ (ρ_ _).hom) ≫ 𝟙 _
    rw [turn,assoc,← braiding_naturality_right_assoc,← whiskerLeft_comp_assoc,
      HopfObj.antipode_counit]
    simp)

theorem coherence (U V W : C) :
    (β_ U V).hom ▷ W ≫ (β_ (V ⊗ U) W).hom ≫ (α_ W V U).inv =
      (α_ U V W).hom ≫ U ◁ (β_ V W).hom ≫ (β_ U (W ⊗ V)).hom := by
  rw [braiding_naturality_left_assoc,braiding_tensor_left_hom,braiding_tensor_right_hom]
  simp only [assoc]

instance monoidal : (functor A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := oneIso A
      μIso := tensorIso A
      μIso_hom_natural_left := fun f Y =>
        Monad.Algebra.Hom.ext (braiding_naturality_left f.unmop.f Y.unmop.A)
      μIso_hom_natural_right := fun X f =>
        Monad.Algebra.Hom.ext (braiding_naturality_right X.unmop.A f.unmop.f)
      associativity := fun X Y Z =>
        Monad.Algebra.Hom.ext (coherence X.unmop.A Y.unmop.A Z.unmop.A)
      left_unitality := fun X => Monad.Algebra.Hom.ext (by
        let U := X.unmop.A
        change (λ_ U).hom = (𝟙 (𝟙_ C)) ▷ U ≫ (β_ (𝟙_ C) U).hom ≫ (ρ_ U).hom
        simp)
      right_unitality := fun X => Monad.Algebra.Hom.ext (by
        let U := X.unmop.A
        change (ρ_ U).hom = U ◁ 𝟙 (𝟙_ C) ≫ (β_ U (𝟙_ C)).hom ≫ (λ_ U).hom
        simp) }

end Switch
end CatLib.Bimonad
