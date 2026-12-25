/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:02:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.FreydMaps


/-! # Freyd's kernel presentation in an arbitrary abelian category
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

variable (hp : Coker f p) (hq : Coker g q)

include hq in
theorem epi [Epi p] : Epi (bottom g a p q b wq w) := by
  apply (epi_iff_surjective_up_to_refinements _).mpr
  intro T t
  obtain ⟨U,e,_,u,he⟩ := surjective_up_to_refinements_of_epi p (t ≫ kernel.ι b)
  have h : (u ≫ a) ≫ q = 0 := by
    rw [assoc,w,← assoc,← he,assoc,assoc,kernel.condition,comp_zero,comp_zero]
  obtain ⟨V,d,_,v,hd⟩ := (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
    (hq.isColimit wq) (u ≫ a)).mp h
  let x := biprod.lift (d ≫ u) (-v)
  have hx : x ≫ first g a = 0 := by
    rw [show x = biprod.lift (d ≫ u) (-v) from rfl,first,biprod.lift_desc,
      Preadditive.neg_comp,assoc,hd,add_neg_cancel]
  refine ⟨V,d ≫ e,inferInstance,kernel.lift _ x hx,?_⟩
  apply (cancel_mono (kernel.ι b)).mp
  rw [assoc,assoc,assoc,bottom_ι,kernel.lift_ι_assoc]
  dsimp only [x]
  rw [biprod.lift_fst_assoc,assoc,he]

include hp in
theorem middle :
    (ShortComplex.mk _ _ (condition f g a p q b wp wq w)).Exact := by
  apply (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
  intro T t ht
  have h : (t ≫ kernel.ι (first g a) ≫ biprod.fst) ≫ p = 0 := by
    change t ≫ bottom g a p q b wq w = 0 at ht
    rw [assoc,assoc,← bottom_ι g a p q b wq w,← assoc,ht,zero_comp]
  obtain ⟨U,e,_,u,he⟩ := (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
    (hp.isColimit wp) _).mp h
  let x := biprod.lift (e ≫ t ≫ kernel.ι (first g a)) (-u)
  have hx : x ≫ second f g a = 0 := by
    apply biprod.hom_ext
    · dsimp only [x,second]
      rw [assoc,biprod.lift_fst,Preadditive.comp_add,biprod.lift_fst_assoc,
        biprod.lift_snd_assoc,Preadditive.neg_comp,assoc,assoc,he,add_neg_cancel,zero_comp]
    · dsimp only [x,second]
      rw [assoc,biprod.lift_snd,biprod.lift_fst_assoc,assoc,assoc,kernel.condition,
        comp_zero,comp_zero,zero_comp]
  refine ⟨U,e,inferInstance,kernel.lift _ x hx,?_⟩
  apply (cancel_mono (kernel.ι (first g a))).mp
  change _ = (kernel.lift _ x hx ≫ top f g a) ≫ _
  rw [assoc,assoc,top_ι,kernel.lift_ι_assoc]
  exact (biprod.lift_fst _ _).symm

include wp hp hq in
/-- Lemma 13. The kernel on the right is the cokernel of the
projection between the two kernels in Figure 1. -/
theorem cokernel :
    Coker (top f g a) (bottom g a p q b wq w) := by
  have : Epi p := ⟨fun u v h => (hp _ (p ≫ v) (by rw [← assoc,wp,zero_comp])).unique h rfl⟩
  have := epi g a p q b wq w hq
  exact Coker.ofIsColimit (condition f g a p q b wp wq w)
    (middle f g a p q b wp wq w hp).gIsCokernel

end Freyd

end CatLib.Kelly.Finite
