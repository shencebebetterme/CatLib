/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:40:13 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.BlockOperators
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Placing a common word after an arbitrary tensor factor

The shift of an endomorphism is controlled by the normal forms on the
tower. It does not use a braiding to move a block of tensor factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory FusionCenter TensorLink
open MonoidalLinear MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {X Y Z A B : C} {X' Y' Z' A' B' : D} [Simple X] [Simple X']
    {p : Parameters} {σ : Shape} {s : LocalRule p X σ} {t : LocalRule p X' σ}
    {n : ℕ}

namespace Place

def prepend (P : Place X X' Z Z') : ∀ n, Place X X' (Z ⊗ tower X n) (Z' ⊗ tower X' n)
  | 0 => P.change (ρ_ Z).symm (ρ_ Z').symm
  | n+1 => (P.prepend n).next.change (α_ Z (tower X n) X) (α_ Z' (tower X' n) X')

def append (P : Place X X' Z Z') (Q : Place X X' Y Y') : Place X X' (Z ⊗ Y) (Z' ⊗ Y') :=
  (P.prepend Q.length).change (whiskerLeftIso Z Q.left) (whiskerLeftIso Z' Q.right)

variable (P : Place X X' Z Z')

omit [Simple X] in
private theorem shift_last (a : X ⊗ X ⟶ X ⊗ X) :
    (α_ Z (Y ⊗ X) X).inv ≫ (α_ Z Y X).inv ▷ X ≫ last (Z ⊗ Y) a ≫
      (α_ Z Y X).hom ▷ X ≫ (α_ Z (Y ⊗ X) X).hom = Z ◁ last Y a := by
  simp only [last,whiskerLeft_comp]
  monoidal

theorem prefix_last {a : X ⊗ X ⟶ X ⊗ X} {a' : X' ⊗ X' ⟶ X' ⊗ X'}
    (h : ∀ n, Both s t (n+2) (last (tower X n) a) (last (tower X' n) a')) :
    Matched s t (P.prepend (n+2)) (P.prepend (n+2)) (Z ◁ last (tower X n) a)
      (Z' ◁ last (tower X' n) a') := by
  let Q := P.prepend n
  let e := α_ Z (tower X n) X
  let e' := α_ Z' (tower X' n) X'
  let v := α_ Z (tower X n ⊗ X) X
  let v' := α_ Z' (tower X' n ⊗ X') X'
  rw [← shift_last,← shift_last]
  exact ((P.prepend (n+1)).next.backward v v').comp
    ((Matched.next (s:=s) (t:=t) (Q.next.backward e e')).comp
      ((Q.last_of h).comp ((Matched.next (s:=s) (t:=t) (Q.next.forward e e')).comp
        ((P.prepend (n+1)).next.forward v v'))))

theorem prefix_up {f : tower X n ⟶ tower X n} {f' : tower X' n ⟶ tower X' n}
    (h : Matched s t (P.prepend n) (P.prepend n) (Z ◁ f) (Z' ◁ f')) :
    Matched s t (P.prepend (n+1)) (P.prepend (n+1)) (Z ◁ (f ▷ X)) (Z' ◁ (f' ▷ X')) := by
  let e := α_ Z (tower X n) X
  let e' := α_ Z' (tower X' n) X'
  have a := ((P.prepend n).next.backward e e').comp
    (h.next.comp ((P.prepend n).next.forward e e'))
  simp only [e,e',associator_naturality_middle,Iso.inv_hom_id_assoc] at a
  exact a

theorem prepend_of {f : tower X n ⟶ tower X n} {f' : tower X' n ⟶ tower X' n}
    (h : Both s t n f f') : Matched s t (P.prepend n) (P.prepend n) (Z ◁ f) (Z' ◁ f') := by
  refine h.induction
    (R:=fun i g g' => Matched s t (P.prepend i) (P.prepend i) (Z ◁ g) (Z' ◁ g')) ?_
    (fun _ _ _ z => P.prefix_up z)
    (fun _ => P.prefix_last (a:=s.operator) (a':=t.operator) (Both.cross s t))
    (fun _ => P.prefix_last (a:=σ.cut X s.unit) (a':=σ.cut X' t.unit) (Both.proj s t))
  intro i
  constructor
  · rw [whiskerLeft_id,whiskerLeft_id]
    exact Matched.same
  · intro a b a' b' v w
    rw [whiskerLeft_comp,whiskerLeft_comp]
    exact v.comp w
  · intro a b a' b' v w
    rw [whiskerLeft_add,whiskerLeft_add]
    exact v.add w
  intro z a a' v
  rw [whiskerLeft_smul,whiskerLeft_smul]
  exact v.smul z

theorem append_of {Q : Place X X' Y Y'} {f : Y ⟶ Y} {f' : Y' ⟶ Y'}
    (h : Matched s t Q Q f f') : Matched s t (P.append Q) (P.append Q) (Z ◁ f) (Z' ◁ f') := by
  let v := whiskerLeftIso Z Q.left
  let v' := whiskerLeftIso Z' Q.right
  have a := ((P.prepend Q.length).backward v v').comp
    ((P.prepend_of (Matched.self_iff.mp h)).comp ((P.prepend Q.length).forward v v'))
  simp only [v,v',whiskerLeftIso_hom,whiskerLeftIso_inv,← whiskerLeft_comp,assoc,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,comp_id] at a
  exact a

end Place
end CatLib.BraidTower
