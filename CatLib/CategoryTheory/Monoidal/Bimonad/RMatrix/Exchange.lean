/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:58:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Free
public import CatLib.CategoryTheory.MonadSections
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Natural exchanges on the base and on bimonad algebras

The two-variable correspondence of Bruguières–Virelizier, Lemma 1.3,
specialized to the source and target of the R-matrix.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C}

@[ext]
structure Exchange (T : Monad C) where
  app (X Y : C) : X ⊗ Y ⟶ T.obj Y ⊗ T.obj X
  natural {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g) ≫ app Y W = app X Z ≫ (T.map g ⊗ₘ T.map f)

@[ext]
structure ModuleExchange (T : Monad C) where
  app (M N : T.Algebra) : M.A ⊗ N.A ⟶ N.A ⊗ M.A
  natural {M N P Q : T.Algebra} (f : M ⟶ N) (g : P ⟶ Q) :
    (f.f ⊗ₘ g.f) ≫ app N Q = app M P ≫ (g.f ⊗ₘ f.f)

attribute [reassoc] Exchange.natural ModuleExchange.natural

def Exchange.sharp (R : Exchange T) : ModuleExchange T where
  app M N := R.app M.A N.A ≫ (N.a ⊗ₘ M.a)
  natural f g := by
    rw [R.natural_assoc,tensorHom_comp_tensorHom,f.h,g.h,Category.assoc,tensorHom_comp_tensorHom]

def ModuleExchange.flat (r : ModuleExchange T) : Exchange T where
  app X Y := (T.η.app X ⊗ₘ T.η.app Y) ≫ r.app (T.free.obj X) (T.free.obj Y)
  natural {X Y Z W} f g := by
    have h := r.natural (T.free.map f) (T.free.map g)
    rw [← Category.assoc,tensorHom_comp_tensorHom,T.unit_naturality C f,T.unit_naturality C g,
      ← tensorHom_comp_tensorHom,Category.assoc,Category.assoc]
    exact congrArg (fun u => (T.η.app X ⊗ₘ T.η.app Z) ≫ u) h

@[simp] theorem Exchange.sharp_flat (R : Exchange T) : R.sharp.flat = R := by
  ext X Y
  change (T.η.app X ⊗ₘ T.η.app Y) ≫ R.app (T.obj X) (T.obj Y) ≫
    (T.μ.app Y ⊗ₘ T.μ.app X) = _
  erw [R.natural_assoc (T.η.app X) (T.η.app Y),tensorHom_comp_tensorHom,T.right_unit,T.right_unit]
  simp

@[simp] theorem ModuleExchange.flat_sharp (r : ModuleExchange T) : r.flat.sharp = r := by
  ext M N
  have e := r.natural (action M) (action N)
  change (M.a ⊗ₘ N.a) ≫ _ = _ ≫ (N.a ⊗ₘ M.a) at e
  change ((_ ⊗ₘ _) ≫ _) ≫ (N.a ⊗ₘ M.a) = _
  rw [Category.assoc,← e,← Category.assoc,tensorHom_comp_tensorHom,M.unit,N.unit]
  simp

def exchangeEquiv (T : Monad C) : Exchange T ≃ ModuleExchange T :=
  ⟨Exchange.sharp,ModuleExchange.flat,Exchange.sharp_flat,ModuleExchange.flat_sharp⟩

namespace Exchange
variable (R S : Exchange T)

/-- The convolution of two switches evaluated on generators. -/
def Inverse (R S : Exchange T) := ∀ X Y,
  R.app X Y ≫ S.app (T.obj Y) (T.obj X) ≫ (T.μ.app X ⊗ₘ T.μ.app Y) =
    (T.η.app X ⊗ₘ T.η.app Y)

theorem inverse_iff : R.Inverse S ↔
    ∀ M N : T.Algebra, R.sharp.app M N ≫ S.sharp.app N M = 𝟙 _ := by
  constructor
  · intro h M N
    have e := congrArg (fun f => f ≫ (M.a ⊗ₘ N.a)) (h M.A N.A)
    simp only [Category.assoc,tensorHom_comp_tensorHom,M.assoc,N.assoc,M.unit,N.unit] at e
    simp only [sharp,Category.assoc,S.natural_assoc,tensorHom_comp_tensorHom]
    simpa only [tensorHom_id,id_whiskerRight,Functor.id_obj] using e
  · intro h X Y
    have e := congrArg (fun f => (T.η.app X ⊗ₘ T.η.app Y) ≫ f) (h (T.free.obj X) (T.free.obj Y))
    erw [← Category.assoc,Category.comp_id] at e
    change R.sharp.flat.app X Y ≫ S.sharp.app (T.free.obj Y) (T.free.obj X) = _ at e
    rw [R.sharp_flat] at e
    exact e

end Exchange
end CatLib.Bimonad
