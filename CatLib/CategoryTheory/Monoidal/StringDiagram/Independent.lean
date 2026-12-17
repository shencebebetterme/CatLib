/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:10:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.ColorCount
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Independent insertions multiply the number of colorings -/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Functor.LaxMonoidal Functor.OplaxMonoidal
namespace Colors
universe u
variable {I : Type u}
open Boundary
variable {W X Y Z : Colors}

theorem row_left (g : X ⟶ Y) (a : Z × X.carrier) :
    ∑ b, (Z ◁ g) a b = ∑ b, g a.2 b := by
  change (∑ b : Z × Y, (𝟙 Z) a.1 b.1 * g a.2 b.2) = _
  simp [Fintype.sum_prod_type,← push_id,push]

theorem row_right (g : X ⟶ Y) (a : X.carrier × Z) :
    ∑ b, (g ▷ Z) a b = ∑ b, g a.1 b := by
  change (∑ b : Y × Z, g a.1 b.1 * (𝟙 Z) a.2 b.2) = _
  simp [Fintype.sum_prod_type,← push_id,push]

theorem col_left (g : X ⟶ Y) (b : Z × Y.carrier) :
    ∑ a, (Z ◁ g) a b = ∑ a, g a b.2 := by
  change (∑ a : Z × X, (𝟙 Z) a.1 b.1 * g a.2 b.2) = _
  simp [Fintype.sum_prod_type,← push_id,push]

theorem col_right (g : X ⟶ Y) (b : Y.carrier × Z) :
    ∑ a, (g ▷ Z) a b = ∑ a, g a b.1 := by
  change (∑ a : X × Z, g a.1 b.1 * (𝟙 Z) a.2 b.2) = _
  simp [Fintype.sum_prod_type,← push_id,push]

variable (c : I → Colors) {x y : Boundary I}

theorem row_place (g : empty.obj c ⟶ y.obj c) (k : Frame I)
    (a : ((k.plug empty).obj c).carrier) :
    ∑ b, (k.place c g) a b = mass g := by
  induction k with
  | hole =>
    change (∑ b, g a b) = ∑ i : Unit, ∑ b, g i b
    rw [Fintype.sum_unique (fun i : Unit => ∑ b, g i b)]
    rfl
  | left z k ih => exact (row_left (Z := z.obj c) (k.place c g) a).trans (ih _)
  | right k z ih => exact (row_right (Z := z.obj c) (k.place c g) a).trans (ih _)

theorem col_place (f : x.obj c ⟶ empty.obj c) (k : Frame I)
    (b : ((k.plug empty).obj c).carrier) :
    ∑ a, (k.place c f) a b = mass f := by
  induction k with
  | hole =>
    change (∑ a, f a b) = ∑ a, ∑ i : Unit, f a i
    simp_rw [Fintype.sum_unique]
    rfl
  | left z k ih => exact (col_left (Z := z.obj c) (k.place c f) b).trans (ih _)
  | right k z ih => exact (col_right (Z := z.obj c) (k.place c f) b).trans (ih _)

theorem mass_after (k : Frame I) (f : x.obj c ⟶ (k.plug empty).obj c) (g : empty.obj c ⟶ y.obj c) :
    mass (f ≫ k.place c g) = mass f * mass g := by
  unfold mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [comp_apply]
  rw [Finset.sum_comm,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum,row_place]; rfl

theorem mass_before (k : Frame I) (f : x.obj c ⟶ empty.obj c) (g : (k.plug empty).obj c ⟶ y.obj c) :
    mass (k.place c f ≫ g) = mass f * mass g := by
  simp only [mass,comp_apply]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (y.obj c).carrier))]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul,col_place]; rfl

theorem mass_perm_pre (i : X.carrier ≃ Y.carrier) (f : Y ⟶ Z) :
    mass (perm i ≫ f) = mass f := by rw [perm_pull,mass_pull]

theorem mass_perm_post (i : X.carrier ≃ Y.carrier) (f : W ⟶ X) :
    mass (f ≫ perm i) = mass f := mass_push f i

theorem mass_forward (f : W ⟶ X ⊗ 𝟙_ Colors) (g : 𝟙_ Colors ⊗ Y ⟶ Z) :
    mass (f ▷ Y ≫ (α_ X (𝟙_ Colors) Y).hom ≫ X ◁ g) = mass f * mass g := by
  have e : f ▷ Y ≫ (α_ X (𝟙_ Colors) Y).hom ≫ X ◁ g =
      (f ≫ (ρ_ X).hom) ⊗ₘ ((λ_ Y).inv ≫ g) := by rw [tensorHom_def]; monoidal
  rw [e,mass_tensor]
  erw [mass_perm_post,mass_perm_pre]

theorem mass_backward (f : W ⟶ 𝟙_ Colors ⊗ Y) (g : X ⊗ 𝟙_ Colors ⟶ Z) :
    mass (X ◁ f ≫ (α_ X (𝟙_ Colors) Y).inv ≫ g ▷ Y) = mass f * mass g := by
  have e : X ◁ f ≫ (α_ X (𝟙_ Colors) Y).inv ≫ g ▷ Y =
      ((ρ_ X).inv ≫ g) ⊗ₘ (f ≫ (λ_ Y).hom) := by rw [tensorHom_def']; monoidal
  rw [e,mass_tensor,mul_comm]
  erw [mass_perm_post,mass_perm_pre]

end Colors
end CatLib.StringDiagram
