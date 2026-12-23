/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:00:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Representation

/-! # Hopf objects acting on the right through reversed tensor order -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace RightAlgebra
open scoped MonObj ComonObj HopfObj
variable (B : @CentralBialg C _ (tensorReversal C))
abbrev obj : C := @CentralBialg.X C _ (tensorReversal C) B

def crossing (X : C) : X ⊗ obj B ⟶ obj B ⊗ X := by
  let := tensorReversal C
  exact B.data.s X

def mul : obj B ⊗ obj B ⟶ obj B := by
  let := tensorReversal C
  exact μ[B.X]

def comul : obj B ⟶ obj B ⊗ obj B := by
  let := tensorReversal C
  exact Δ[B.X]

@[instance_reducible]
def mon : MonObj (obj B) where
  one := by let := tensorReversal C; exact η[B.X]
  mul := mul B
  one_mul := by let := tensorReversal C; exact MonObj.mul_one B.X
  mul_one := by let := tensorReversal C; exact MonObj.one_mul B.X
  mul_assoc := by
    symm
    apply (Iso.eq_inv_comp (α_ _ _ _)).mp
    let := tensorReversal C
    exact MonObj.mul_assoc B.X

@[instance_reducible]
def comon : ComonObj (obj B) where
  counit := by let := tensorReversal C; exact ε[B.X]
  comul := comul B
  counit_comul := by let := tensorReversal C; exact ComonObj.comul_counit B.X
  comul_counit := by let := tensorReversal C; exact ComonObj.counit_comul B.X
  comul_assoc := by
    have h : comul B ≫ comul B ▷ obj B =
        comul B ≫ obj B ◁ comul B ≫ (α_ _ _ _).inv := by
      let := tensorReversal C
      exact ComonObj.comul_assoc B.X
    rw [← assoc _ _ (α_ _ _ _).hom,h,assoc,assoc,Iso.inv_hom_id,comp_id]

variable [BraidedCategory C]

def Standard : Prop := ∀ X, crossing B X = (β_ X (obj B)).hom

theorem swapped (X : C) :
    @CentralHopf.cross C _ (tensorReversal C) X X X (β_ X X).hom X = tensorμ X X X X := by
  change (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ X ≫
    (X ◁ (β_ X X).hom) ▷ X ≫ (α_ _ _ _).inv ▷ X ≫ (α_ _ _ _).hom = _
  unfold tensorμ
  monoidal

@[instance_reducible]
def bimon (b : Standard B) : BimonObj (obj B) := by
  let := mon B
  let := comon B
  refine { mul_comul := ?_,one_comul := ?_,mul_counit := ?_,one_counit := ?_ }
  · rw [← swapped,← b]
    let := tensorReversal C
    exact B.data.mul_comul
  · change _ = (λ_ (𝟙_ C)).inv ≫ _
    rw [unitors_inv_equal]
    let := tensorReversal C
    exact B.data.one_comul
  · change _ = _ ≫ (λ_ (𝟙_ C)).hom
    rw [unitors_equal]
    let := tensorReversal C
    exact B.data.mul_counit
  · let := tensorReversal C
    exact B.data.one_counit

theorem hopf (b : Standard B)
    (h : @CentralBialg.IsHopf C _ (tensorReversal C) B) :
    ∃ k : HopfObj (obj B), IsIso 𝒮[obj B] ∧
      k.toBimonObj = bimon B b := by
  obtain ⟨_,S,h,i⟩ := h
  let k : HopfObj (obj B) := {
    toBimonObj := bimon B b
    antipode := S
    antipode_left := by let := tensorReversal C; exact h.right
    antipode_right := by let := tensorReversal C; exact h.left }
  exact ⟨k,i,rfl⟩

end RightAlgebra
end CatLib.Bimonad
