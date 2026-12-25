/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:01:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Presentable
public import Mathlib.CategoryTheory.Abelian.Refinements


/-! # The two matrices in Freyd's kernel computation

López Franco, Lemma 13, Figure 1. The displayed matrices are
written in terms of the two leftmost maps and the middle vertical
arrow. Commutativity of the right square suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

namespace Freyd

variable {C : Type v} [Category.{u} C] [Abelian C] {X Y X' Y' Q Q' : C}
  (f : X ⟶ Y) (g : X' ⟶ Y') (a : Y ⟶ Y') (p : Y ⟶ Q) (q : Y' ⟶ Q') (b : Q ⟶ Q')
  (wp : f ≫ p = 0) (wq : g ≫ q = 0) (w : a ≫ q = p ≫ b)

def first : Y ⊞ X' ⟶ Y' := biprod.desc a g

def second : (Y ⊞ X') ⊞ X ⟶ Y ⊞ Y' :=
  biprod.lift (biprod.fst ≫ biprod.fst + biprod.snd ≫ f)
    (biprod.fst ≫ first g a)

theorem upper :
    kernel.ι (second f g a) ≫ biprod.fst ≫ first g a = 0 := by
  have e := kernel.condition_assoc (second f g a) biprod.snd
  rwa [second,biprod.lift_snd,zero_comp] at e

theorem lower :
    kernel.ι (second f g a) ≫ biprod.fst ≫ biprod.fst +
      kernel.ι (second f g a) ≫ biprod.snd ≫ f = 0 := by
  have e := kernel.condition_assoc (second f g a) biprod.fst
  rwa [second,biprod.lift_fst,zero_comp,Preadditive.comp_add] at e

def top : kernel (second f g a) ⟶ kernel (first g a) :=
  kernel.lift _ (kernel.ι _ ≫ biprod.fst) (by rw [assoc,upper])

@[reassoc]
theorem top_ι : top f g a ≫ kernel.ι (first g a) = kernel.ι (second f g a) ≫ biprod.fst :=
  kernel.lift_ι _ _ _

include wq w in
theorem right_square : first g a ≫ q = biprod.fst ≫ p ≫ b := by
  apply biprod.hom_ext'
  · rw [first,biprod.inl_desc_assoc,biprod.inl_fst_assoc,w]
  · rw [first,biprod.inr_desc_assoc,biprod.inr_fst_assoc,wq,zero_comp]

def bottom : kernel (first g a) ⟶ kernel b :=
  kernel.lift _ (kernel.ι _ ≫ biprod.fst ≫ p) (by
    rw [assoc,assoc,← right_square g a p q b wq w,kernel.condition_assoc,zero_comp])

@[reassoc]
theorem bottom_ι : bottom g a p q b wq w ≫ kernel.ι b =
    kernel.ι (first g a) ≫ biprod.fst ≫ p := kernel.lift_ι _ _ _

include wp in
theorem condition : top f g a ≫ bottom g a p q b wq w = 0 := by
  apply (cancel_mono (kernel.ι b)).mp
  rw [assoc,bottom_ι,top_ι_assoc,zero_comp]
  have e := congrArg (· ≫ p) (lower f g a)
  simpa only [Preadditive.add_comp,assoc,wp,comp_zero,add_zero,zero_comp] using e

end Freyd

end CatLib.Kelly.Finite
