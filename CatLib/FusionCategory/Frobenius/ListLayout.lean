/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:08:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LayoutJoin

/-! # Flattening a list of disks with their prescribed parentheses -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I C : Type*} [Category* C] [MonoidalCategory C] {F : I → C}
    {X Y Z U : C}


namespace Slots
variable {J : Type*} (D : J → C)

/-- List order, like the strand numbers, starts at the right. -/
def obj : List J → C
  | [] => 𝟙_ C
  | j::l => obj l ⊗ D j

def cut : (u v : List J) → obj D (u ++ v) ≅ obj D v ⊗ obj D u
  | [], v => (ρ_ (obj D v)).symm
  | x::u, v => whiskerRightIso (cut u v) (D x) ≪≫ α_ _ _ _

variable (L : ∀ j, Layout F (D j))

def assemble : (u : List J) → Layout F (obj D u)
  | [] => Layout.empty F
  | j::u => (assemble u).join (L j)

theorem cut_assemble (u v : List J) :
    assemble D L (u ++ v) =
    ((assemble D L v).join (assemble D L u)).pre F (cut D u v).hom := by
  induction u with
  | nil =>
    change assemble D L v =
      ((assemble D L v).join (Layout.empty F)).pre F (ρ_ (obj D v)).inv
    rw [Layout.join_empty,Layout.pre_pre,Iso.inv_hom_id,Layout.pre_id]
  | cons x u ih =>
    change (assemble D L (u ++ v)).join (L x) =
      ((assemble D L v).join ((assemble D L u).join (L x))).pre F
        ((cut D u v).hom ▷ D x ≫ (α_ _ _ _).hom)
    rw [ih,Layout.pre_join,Layout.assoc,Layout.pre_pre]

theorem size_append (u v : List J) :
    (assemble D L (u ++ v)).size = (assemble D L v).size + (assemble D L u).size := by
  rw [cut_assemble]
  rfl

theorem assemble_iso (iso : ∀ j, IsIso (L j).map) (u : List J) :
    IsIso (assemble D L u).map := by
  induction u with
  | nil => exact inferInstanceAs (IsIso (𝟙 (𝟙_ C)))
  | cons x u ih =>
    let := iso x
    exact Layout.isIso_join _ _

local notation "M" => assemble D L

/-- Actual strand offsets, counting from the right. -/
def Offset (w : List J) (i : ℕ) : Prop :=
  ∃ u v, w = u ++ v ∧ (M u).size = i

theorem offsets {w : List J} {x y : ℕ} (hx : Offset D L w x) (hy : Offset D L w y)
    (xy : x < y) :
    ∃ u v z, w = u ++ (v ++ z) ∧ (M u).size = x ∧ (M v).size = y-x := by
  obtain ⟨u,u',rfl,hx⟩ := hx
  obtain ⟨a,b,eq,hy⟩ := hy
  rcases List.append_eq_append_iff.mp eq with ⟨v,rfl,rfl⟩|⟨v,rfl,rfl⟩
  · rw [size_append] at hy
    exact ⟨u,v,b,rfl,hx,by omega⟩
  · rw [size_append] at hx
    omega

end Slots
end CatLib.Frobenius.Disk
