/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:09:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Coherence
public import Mathlib.RingTheory.Finiteness.Basic


/-! # Testing images of maps out of finitely generated presheaves

Suppose all composites from a fixed representable through each
generator to the specified target lie in a finitely generated
submodule. Then this remains true for any finite sum, and hence
for any epimorphic image of a finite sum.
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

variable {k : Type u} [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]

variable {M N : Ambient k X} (A : X) (p : M ⟶ N)

def BoundedImage (A : X) (p : M ⟶ N) : Prop :=
  ∃ W : Submodule k ((represent k X).obj A ⟶ N),
    W.FG ∧ ∀ a : (represent k X).obj A ⟶ M, a ≫ p ∈ W

theorem boundedImage_zero (h : p = 0) : BoundedImage A p :=
  ⟨⊥,Submodule.fg_bot,fun a => by rw [h,comp_zero]; exact Submodule.zero_mem _⟩

theorem boundedImage_finite [Module.Finite k ((represent k X).obj A ⟶ M)] :
    BoundedImage A p :=
  ⟨_,Submodule.fg_range (Linear.rightComp k ((represent k X).obj A) p),
    fun a => ⟨a,rfl⟩⟩

theorem boundedImage_sums {P : Ambient k X} (s : Sums (represent k X).obj P)
    (h : ∀ Z, ∀ a : (represent k X).obj Z ⟶ M, BoundedImage A (a ≫ p))
    (b : P ⟶ M) : BoundedImage A (b ≫ p) := by
  classical
  induction s with
  | single Z => exact h Z b
  | @two U V _ _ l r =>
    obtain ⟨W,g,h₁⟩ := l (biprod.inl ≫ b)
    obtain ⟨L,e,h₂⟩ := r (biprod.inr ≫ b)
    refine ⟨W ⊔ L,g.sup e,fun a => ?_⟩
    have left := h₁ (a ≫ biprod.fst)
    have right := h₂ (a ≫ biprod.snd)
    refine Submodule.mem_sup.mpr ⟨_,left,_,right,?_⟩
    have eq := congrArg (fun t => a ≫ t ≫ b ≫ p) (biprod.total (X := U) (Y := V))
    simpa only [Preadditive.add_comp,Preadditive.comp_add,assoc,id_comp] using eq
  | @sum J _ f _ ih =>
    let := Fintype.ofFinite J
    choose W g hw using fun j => ih j (biproduct.ι f j ≫ b)
    refine ⟨⨆ j, W j,Submodule.fg_iSup W g,fun a => ?_⟩
    have eq := congrArg (fun t => a ≫ t ≫ b ≫ p) (biproduct.total (f := f))
    simp only [Preadditive.sum_comp,Preadditive.comp_sum,assoc,id_comp] at eq
    rw [← eq]
    exact Submodule.sum_mem _ (fun j _ => (le_iSup W j) (by
      simpa only [assoc] using hw j (a ≫ biproduct.π f j)))

theorem boundedImage_fg (s : FG M)
    (h : ∀ Z, ∀ a : (represent k X).obj Z ⟶ M, BoundedImage A (a ≫ p)) :
    BoundedImage A p := by
  obtain ⟨P,t,b,_⟩ := s
  obtain ⟨W,g,u⟩ := boundedImage_sums A p t h b
  refine ⟨W,g,fun a => ?_⟩
  simpa only [← assoc,Projective.factorThru_comp] using u (Projective.factorThru a b)

end CatLib.Kelly.Finite
