/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:40:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.TransportActions

/-! # Ordinary stabilizer actions on multiplicities of module endofunctors -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Category
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped Classical MonoidalLeftAction
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
    {H : Type*} [Group H] {X : M}

/-- Chosen isomorphisms fixing a simple object. The comparison between
two successive translations and one translation incorporates any scalar
twist in their multiplication. -/
structure Stabilizer (H : Type*) [Group H] (X : M) where
  L : H → C
  e (a : H) : L a ⊙ₗ X ≅ X
  mul (a b : H) : L a ⊗ L b ≅ L (a*b)
  comp (a b : H) : (mul a b).hom ⊵ₗ X ≫ (e (a*b)).hom =
    (αₗ (L a) (L b) X).hom ≫ L a ⊴ₗ (e b).hom ≫ (e a).hom
  faithful (a : H) : (actionLeft M (L a)).Faithful

namespace Stabilizer
variable (s : Stabilizer (C := C) H X)
    (F : ModuleFunctor C M M)
local notation "T" => F.toFunctor

/-- Translation on the image of X. -/
def image (a : H) : s.L a ⊙ₗ (T).obj X ≅ (T).obj X :=
  μₗIso (T) (s.L a) X ≪≫ (T).mapIso (s.e a)

theorem image_mul (a b : H) :
    (s.mul a b).hom ⊵ₗ (T).obj X ≫ (s.image F (a*b)).hom =
    (αₗ (s.L a) (s.L b) ((T).obj X)).hom ≫
      s.L a ⊴ₗ (s.image F b).hom ≫ (s.image F a).hom := by
  simp only [image,Iso.trans_hom,Functor.mapIso_hom,μₗIso]
  rw [μₗ_naturality_left_assoc,← (T).map_comp,s.comp]
  simp

def move (a : H) (f : X ⟶ (T).obj X) : X ⟶ (T).obj X :=
  (s.e a).inv ≫ s.L a ⊴ₗ f ≫ (s.image F a).hom

@[reassoc] theorem cancel (a : H) (f : X ⟶ (T).obj X) :
    (s.e a).hom ≫ s.move F a f = s.L a ⊴ₗ f ≫ (s.image F a).hom :=
  (s.e a).hom_inv_id_assoc _

theorem move_mul (a b : H) (f : X ⟶ (T).obj X) :
    s.move F (a*b) f = s.move F a (s.move F b f) := by
  apply (cancel_epi (s.e (a*b)).hom).mp
  apply (cancel_epi ((actionRight C X).map (s.mul a b).hom)).mp
  change (s.mul a b).hom ⊵ₗ X ≫ _ = (s.mul a b).hom ⊵ₗ X ≫ _
  rw [cancel,← action_exchange_assoc,image_mul,← assoc _ (s.e (a*b)).hom,s.comp,
    assoc,assoc,cancel,← actionHomRight_comp_assoc,cancel,actionHomRight_comp,
    assoc,tensor_actionHomRight]
  simp

theorem move_injective (a : H) : Function.Injective (s.move F a) := by
  intro f g eq
  let := s.faithful a
  apply (actionLeft M (s.L a)).map_injective
  apply (cancel_mono (s.image F a).hom).mp
  exact (s.cancel F a f).symm.trans ((congrArg ((s.e a).hom ≫ ·) eq).trans (s.cancel F a g))

@[simp] theorem move_one (f : X ⟶ (T).obj X) : s.move F 1 f = f := by
  apply s.move_injective F 1
  rw [← move_mul,mul_one]

theorem move_map {G : ModuleFunctor C M M} (u : F ⟶ G) (a : H) (f : X ⟶ (T).obj X) :
    s.move G a (f ≫ u.hom.app X) = s.move F a f ≫ u.hom.app X := by
  simp only [move,image,Iso.trans_hom,μₗIso,Functor.mapIso_hom,assoc,actionHomRight_comp]
  rw [← reassoc_of% (u.comm _ _),u.hom.naturality]

theorem move_comp (G : ModuleFunctor C M M) (a : H)
    (f : X ⟶ (T).obj X) (g : X ⟶ G.toFunctor.obj X) :
    s.move (F.comp G) a (g ≫ G.toFunctor.map f) =
      s.move G a g ≫ G.toFunctor.map (s.move F a f) := by
  apply (cancel_epi (s.e a).hom).mp
  rw [cancel,cancel_assoc]
  change s.L a ⊴ₗ (g ≫ G.toFunctor.map f) ≫
    (μₗ G.toFunctor (s.L a) ((T).obj X) ≫ G.toFunctor.map (μₗ (T) (s.L a) X)) ≫
      G.toFunctor.map ((T).map (s.e a).hom) = _
  simp only [image,Iso.trans_hom,μₗIso,Functor.mapIso_hom,assoc,actionHomRight_comp]
  rw [μₗ_naturality_right_assoc,← G.toFunctor.map_comp,← G.toFunctor.map_comp,
    ← G.toFunctor.map_comp,cancel]
  rfl

end Stabilizer

end CatLib.ModuleFunctor
