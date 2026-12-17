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
local notation "cc" => conjugateCarrier

theorem conjugateCarrier_mul (g h : G) (X Y : D) (f : X.obj ⟶ Y.obj) :
    cc (g*h) X Y f = cc g X Y (cc h X Y f) := by
  apply (cancel_epi ((act C g).map (X.u h).hom ≫ (X.u g).hom)).mp
  conv_lhs => rw [X.mul]
  simp only [conjugateCarrier,Category.assoc,Iso.hom_inv_id_assoc,Functor.map_comp]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (act C g).map_id, Category.id_comp, Y.mul]
  exact ((mulIso C g h).hom.naturality_assoc f (Y.u (g*h)).hom).symm

theorem conjugateCarrier_one (X Y : D) (f : X.obj ⟶ Y.obj) : cc 1 X Y f = f := by
  obtain ⟨a,rfl⟩ := conjugateCarrier_surjective 1 X Y f
  rw [← conjugateCarrier_mul,one_mul]

/-- The largest subgroup for which every arrow between underlying objects
of the selected family intertwines the restricted equivariance maps. -/
def carrierKernel (P : ObjectProperty D) : Subgroup G where
  carrier := {g | ∀ X Y : D, P X → P Y → ∀ f : X.obj ⟶ Y.obj, cc g X Y f = f}
  one_mem' := fun X Y _ _ f => conjugateCarrier_one X Y f
  mul_mem' {g h} a b X Y x y f := by
    rw [conjugateCarrier_mul,b X Y x y f,a X Y x y f]
  inv_mem' {g} a X Y x y f := by
    rw [← a X Y x y (cc g⁻¹ X Y f),← conjugateCarrier_mul,mul_inv_cancel,conjugateCarrier_one]

instance carrierKernel_normal (P : ObjectProperty D) : (carrierKernel P).Normal where
  conj_mem h hh g X Y x y f := by
    rw [conjugateCarrier_mul,conjugateCarrier_mul,hh X Y x y,← conjugateCarrier_mul,
      mul_inv_cancel,conjugateCarrier_one]

theorem carrierKernel_antitone {P Q : ObjectProperty D} (h : P ≤ Q) :
    carrierKernel Q ≤ carrierKernel P :=
  fun _ a X Y x y => a X Y (h _ x) (h _ y)

theorem mem_carrierKernel_iff (P : ObjectProperty D) (g : G) :
    g ∈ carrierKernel P ↔ ∀ X Y : D, P X → P Y → ∀ f : X.obj ⟶ Y.obj,
      (X.u g).hom ≫ f = (act C g).map f ≫ (Y.u g).hom := by
  change (∀ X Y : D, P X → P Y → ∀ f : X.obj ⟶ Y.obj, cc g X Y f = f) ↔ _
  simp only [conjugateCarrier, Iso.inv_comp_eq, eq_comm (a := (act C g).map _ ≫ _)]

section
variable [Preadditive C] [∀ g : G, (act C g).Additive] [Fintype G]

/-- Averaging an arbitrary carrier arrow gives a morphism in the equivariantization. -/
def carrierSum (X Y : D) (f : X.obj ⟶ Y.obj) : X ⟶ Y where
  hom := ∑ g : G, cc g X Y f
  comm h := by
    have e : cc h X Y (∑ g : G, cc g X Y f) = ∑ g : G, cc g X Y f := by
      trans ∑ g : G, cc h X Y (cc g X Y f)
      · simp only [conjugateCarrier,Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
      · simp only [← conjugateCarrier_mul]
        exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => cc g X Y f)
    exact ((X.u h).inv_comp_eq.mp e).symm
end
end CatLib.EquivariantObject
