/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:08:09 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.FusionCategory.Frobenius.FreeBimodule
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Balancing equations on elements of internal bimodules

The product of two generalized elements is their tensor followed by the
balancing projection. Naturality, associativity and the two unit equations
are those of the lax monoidal forgetful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

open MonObj

/-- Endobimodules of an algebra object. -/
abbrev Modules (R : C) [MonObj R] := Bimod (Mon.mk R) (Mon.mk R)

variable (M N P : Modules A)

abbrev q : M.X ⊗ N.X ⟶ (M ⊗ N).X := bimoduleTensorQuotient (Mon.mk A) M N

instance : Epi (q M N) := coequalizer.π_epi ..
instance (X : C) : Epi (X ◁ q M N) :=
  inferInstanceAs (Epi ((tensorLeft X).map (coequalizer.π _ _)))
instance (X : C) : Epi (q M N ▷ X) :=
  inferInstanceAs (Epi ((tensorRight X).map (coequalizer.π _ _)))

@[reassoc] theorem balance :
    M.actRight ▷ N.X ≫ q M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ N.actLeft ≫ q M N := by
  rw [← assoc (α_ _ _ _).hom]
  exact coequalizer.condition _ _

@[reassoc] theorem left :
    A ◁ q M N ≫ (M ⊗ N).actLeft = (α_ A M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ q M N :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft M N

@[reassoc] theorem rightAct :
    q M N ▷ A ≫ (M ⊗ N).actRight = (α_ M.X N.X A).hom ≫ M.X ◁ N.actRight ≫ q M N :=
  Bimod.TensorBimod.π_tensor_id_actRight M N

local notation "U" => Bimod.forget (Mon.mk A) (B := Mon.mk A)
open Functor.LaxMonoidal

@[reassoc] theorem q_assoc :
    q M N ▷ P.X ≫ q (M ⊗ N) P ≫ (α_ M N P).hom.hom =
      (α_ M.X N.X P.X).hom ≫ M.X ◁ q N P ≫ q M (N ⊗ P) :=
  Functor.LaxMonoidal.associativity (U) M N P

@[reassoc] theorem q_left :
    q (𝟙_ (Modules A)) M ≫ (λ_ M).hom.hom = M.actLeft := coequalizer.π_desc ..

@[reassoc] theorem q_right :
    q M (𝟙_ (Modules A)) ≫ (ρ_ M).hom.hom = M.actRight := coequalizer.π_desc ..

variable {M N P}

@[reassoc] theorem q_first (f : M ⟶ N) (P : Modules A) :
    q M P ≫ (f ▷ P).hom = f.hom ▷ P.X ≫ q N P :=
  (μ_natural_left (U) f P).symm

@[reassoc] theorem q_second (M : Modules A) (f : N ⟶ P) :
    q M N ≫ (M ◁ f).hom = M.X ◁ f.hom ≫ q M P :=
  (μ_natural_right (U) M f).symm

@[reassoc] theorem q_natural {R : Modules A} (f : M ⟶ N) (g : P ⟶ R) :
    q M P ≫ (f ⊗ₘ g).hom = (f.hom ⊗ₘ g.hom) ≫ q N R :=
  (μ_natural (U) f g).symm

end CatLib.BimoduleCenter
