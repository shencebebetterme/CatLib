/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:25:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.System
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Maps of cotensor products and compatibility with the two coactions -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)
variable {M N P Q : Comodule H}

@[reassoc] theorem left_co (M N : Comodule H) :
    co (S.obj M N) ≫ H ◁ S.i M N = S.i M N ≫ co M ▷ N.A ≫ (α_ _ _ _).hom :=
  (S.p M N).coaction

@[reassoc] theorem right_co (M N : Comodule H) :
    S.r.rightCoaction (S.obj M N) ≫ S.i M N ▷ H =
      S.i M N ≫ M.A ◁ S.r.rightCoaction N ≫ (α_ M.A N.A H).inv := by
  change (co (S.obj M N) ≫ S.r.s _) ≫ _ = _
  have t : S.i M N ≫ (co M ≫ S.r.s M.A) ▷ N.A ≫ (α_ M.A H N.A).hom =
      S.i M N ≫ M.A ◁ co N := (S.p M N).condition
  rw [assoc,← S.r.natural,S.left_co_assoc,S.r.tensor,Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc,← assoc _ _ (M.A ◁ S.r.s N.A ≫ _),← assoc,t,assoc,
    ← whiskerLeft_comp_assoc]
  rfl

@[reassoc] theorem co_nat (f : M ⟶ P) :
    co M ≫ H ◁ f.f = f.f ≫ co P := f.h

@[reassoc] theorem right_nat_of (b : LaxCentralCoalgebra H) (f : M ⟶ P) :
    b.rightCoaction M ≫ f.f ▷ H = f.f ≫ b.rightCoaction P := by
  change (co M ≫ b.s M.A) ≫ _ = _
  rw [assoc,← b.natural,co_nat_assoc]
  rfl

@[reassoc] theorem first_nat_of (b : LaxCentralCoalgebra H) (f : M ⟶ P) (g : N ⟶ Q) :
    (f.f ⊗ₘ g.f) ≫ b.first P Q =
      b.first M N ≫ (f.f ⊗ₘ H ◁ g.f) := by
  rw [first,first,← assoc,tensorHom_comp_whiskerRight,← right_nat_of b,
    ← whiskerRight_comp_tensorHom,assoc,← tensorHom_id f.f,associator_naturality,
    id_tensorHom,assoc]

@[reassoc] theorem right_nat (f : M ⟶ P) :
    S.r.rightCoaction M ≫ f.f ▷ H = f.f ≫ S.r.rightCoaction P := right_nat_of S.r f

@[reassoc] theorem first_nat (f : M ⟶ P) (g : N ⟶ Q) :
    (f.f ⊗ₘ g.f) ≫ S.r.first P Q =
      S.r.first M N ≫ (f.f ⊗ₘ H ◁ g.f) := first_nat_of S.r f g

@[reassoc] theorem second_nat (f : M ⟶ P) (g : N ⟶ Q) :
    (f.f ⊗ₘ g.f) ≫ second P Q = second M N ≫ (f.f ⊗ₘ H ◁ g.f) := by
  change (f.f ⊗ₘ g.f) ≫ P.A ◁ co Q = M.A ◁ co N ≫ _
  rw [tensorHom_comp_whiskerLeft,whiskerLeft_comp_tensorHom,co_nat]

def lift (f : P.A ⟶ M.A ⊗ N.A) (b : f ≫ S.r.first M N = f ≫ second M N)
    (c : co P ≫ H ◁ f = f ≫ outer M N.A) : P ⟶ S.obj M N where
  f := (S.p M N).lift f b
  h := by
    change co P ≫ H ◁ (S.p M N).lift f b = (S.p M N).lift f b ≫ co (S.obj M N)
    rw [← cancel_mono (H ◁ S.i M N),assoc,← whiskerLeft_comp,assoc,S.left_co]
    change co P ≫ H ◁ ((S.p M N).lift f b ≫ (S.p M N).incl) =
      (S.p M N).lift f b ≫ (S.p M N).incl ≫ _
    rw [Product.fac,Product.fac_assoc,c]
    rfl

def map (f : M ⟶ P) (g : N ⟶ Q) : S.obj M N ⟶ S.obj P Q :=
  S.lift (S.i M N ≫ (f.f ⊗ₘ g.f)) (by
    rw [assoc,S.first_nat,← assoc,show S.i M N ≫ S.r.first M N = _ from (S.p M N).condition,
      assoc,assoc,second_nat]) (by
    rw [whiskerLeft_comp,S.left_co_assoc,outer,assoc,← id_tensorHom,← associator_naturality,
      id_tensorHom,← assoc (co M ▷ N.A),whiskerRight_comp_tensorHom,co_nat,
      ← assoc (f.f ⊗ₘ _),tensorHom_comp_whiskerRight])

@[reassoc] theorem map_i (f : M ⟶ P) (g : N ⟶ Q) :
    (S.map f g).f ≫ S.i P Q = S.i M N ≫ (f.f ⊗ₘ g.f) := (S.p P Q).fac _ _

end Cotensor
end CatLib.Bimonad
