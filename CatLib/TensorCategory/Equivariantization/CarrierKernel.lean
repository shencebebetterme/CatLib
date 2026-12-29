/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:22:19 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.TraceConjugation

/-! # The subgroup acting trivially on carrier morphisms -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => translate

/-- The largest subgroup for which every arrow between underlying objects
of the selected family intertwines the restricted equivariance maps. -/
def carrierKernel (P : ObjectProperty D) : Subgroup G where
  carrier := {g | ∀ X Y : D, P X → P Y → ∀ f : X.obj ⟶ Y.obj, cc g X Y f = f}
  one_mem' := fun X Y _ _ f => translate_one X Y f
  mul_mem' {g h} a b X Y x y f := by
    rw [translate_mul,b X Y x y f,a X Y x y f]
  inv_mem' {g} a X Y x y f := by
    rw [← a X Y x y (cc g⁻¹ X Y f),← translate_mul,mul_inv_cancel,translate_one]

instance carrierKernel_normal (P : ObjectProperty D) : (carrierKernel P).Normal where
  conj_mem h hh g X Y x y f := by
    rw [translate_mul,translate_mul,hh X Y x y,← translate_mul,
      mul_inv_cancel,translate_one]

theorem carrierKernel_antitone {P Q : ObjectProperty D} (h : P ≤ Q) :
    carrierKernel Q ≤ carrierKernel P :=
  fun _ a X Y x y => a X Y (h _ x) (h _ y)

theorem mem_carrierKernel_iff (P : ObjectProperty D) (g : G) :
    g ∈ carrierKernel P ↔ ∀ X Y : D, P X → P Y → ∀ f : X.obj ⟶ Y.obj,
      (X.u g).hom ≫ f = (act C g).map f ≫ (Y.u g).hom := by
  change (∀ X Y : D, P X → P Y → ∀ f : X.obj ⟶ Y.obj, cc g X Y f = f) ↔ _
  simp only [invariant_iff]

section
variable [Preadditive C] [∀ g : G, (act C g).Additive] [Fintype G]

/-- Averaging an arbitrary carrier arrow gives a morphism in the equivariantization. -/
def carrierSum (X Y : D) (f : X.obj ⟶ Y.obj) : X ⟶ Y where
  hom := ∑ g : G, cc g X Y f
  comm h := by
    have e : cc h X Y (∑ g : G, cc g X Y f) = ∑ g : G, cc g X Y f := by
      trans ∑ g : G, cc h X Y (cc g X Y f)
      · simp only [translate,Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
      · simp only [← translate_mul]
        exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => cc g X Y f)
    exact ((X.u h).inv_comp_eq.mp e).symm
end
end CatLib.EquivariantObject
