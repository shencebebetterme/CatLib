/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:42:36 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Convolution on a comodule and a module

For a right comodule M and a left module N the operator on M ⊗ N
obtained by coacting, applying f, and acting is contravariantly
multiplicative in the convolution variable f.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace Galois
variable [MonObj H] [ComonObj H] {M N : C}

structure Coaction (H M : C) [ComonObj H] where
  d : M ⟶ M ⊗ H
  counit : d ≫ M ◁ ε[H] = (ρ_ M).inv
  coassoc : d ≫ d ▷ H ≫ (α_ M H H).hom = d ≫ M ◁ Δ[H]

structure Action (H N : C) [MonObj H] where
  a : H ⊗ N ⟶ N
  unit : η[H] ▷ N ≫ a = (λ_ N).hom
  assoc : (α_ H H N).hom ≫ H ◁ a ≫ a = μ[H] ▷ N ≫ a

variable (u : Coaction H M) (v : Action H N)

def act {X : C} (f : X ⟶ H) : X ⊗ N ⟶ N := f ▷ N ≫ v.a

def op (f : H ⟶ H) : M ⊗ N ⟶ M ⊗ N :=
  u.d ▷ N ≫ (α_ M H N).hom ≫ M ◁ act v f

omit [ComonObj H] in
theorem act_mul (f g : H ⟶ H) :
    H ◁ act v f ≫ act v g =
      (α_ H H N).inv ≫ act v ((g ⊗ₘ f) ≫ μ[H]) := by
  unfold act
  rw [whiskerLeft_comp,assoc,whisker_exchange_assoc g v.a,
    ← Iso.inv_hom_id_assoc (α_ H H N) (H ◁ v.a ≫ v.a),v.assoc,
    MonoidalCategory.tensorHom_def']
  monoidal

theorem op_mul (f g : H ⟶ H) :
    op u v f ≫ op u v g = op u v (Δ[H] ≫ (g ⊗ₘ f) ≫ μ[H]) := by
  have h : u.d ≫ u.d ▷ H = u.d ≫ M ◁ Δ[H] ≫ (α_ M H H).inv := by
    rw [← assoc,← u.coassoc,assoc,assoc,Iso.hom_inv_id,comp_id]
  unfold op
  rw [assoc,assoc,whisker_exchange_assoc,← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc,associator_naturality_right_assoc,← whiskerLeft_comp,
    act_mul,h]
  unfold act
  monoidal

theorem op_unit : op u v (ε[H] ≫ η[H]) = 𝟙 (M ⊗ N) := by
  unfold op act
  rw [comp_whiskerRight,assoc,v.unit,whiskerLeft_comp,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,u.counit]
  monoidal

theorem op_iso (S : H ⟶ H) (l : Δ[H] ≫ S ▷ H ≫ μ[H] = ε[H] ≫ η[H])
    (r : Δ[H] ≫ H ◁ S ≫ μ[H] = ε[H] ≫ η[H]) : IsIso (op u v (𝟙 H)) :=
  ⟨op u v S,by rw [op_mul,tensorHom_id,l,op_unit],
    by rw [op_mul,id_tensorHom,r,op_unit]⟩

end Galois
end CatLib.Bimonad
