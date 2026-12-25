/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:23:20 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Mixed

/-! # Bounds on the number of alternating blocks

A general bound uses two labels at each vertex, with the last label at a
vertex reused at the next one. For two changes it suffices to exhibit a
single interval containing one image and avoiding the other in its interior.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {I J K : SimplexCategory} {r s m n : ℕ} {f : I ⟶ K} {g : J ⟶ K}

/-- A common bound for arbitrary maps to a fixed target. -/
def vertexBlocks (f : I ⟶ K) (g : J ⟶ K) : Blocks (K.len+1) f g where
  left x := x.val + x.val % 2
  right x := x.val + 1 - x.val % 2
  left_le i := by omega
  right_le i := by omega
  left_even i := by omega
  right_odd i := by omega
  left_mono := by
    intro i j h
    have := f.toOrderHom.monotone h
    simp only
    omega
  right_mono := by
    intro i j h
    have := g.toOrderHom.monotone h
    simp only
    omega
  lr i j h := by omega
  rl i j h := by omega

theorem linked_of_length (h : K.len+1 ≤ r) : Linked r f g :=
  Or.inl ⟨(vertexBlocks f g).weaken h⟩

/-- An interval can meet both adjacent exterior blocks at their endpoints. -/
def gapBlocks (x y : Fin (K.len+1)) (h : ∀ i, f.toOrderHom i ≤ x ∨ y ≤ f.toOrderHom i)
    (p : ∀ j, x ≤ g.toOrderHom j) (q : ∀ j, g.toOrderHom j ≤ y) : Blocks 2 f g where
  left z := if z ≤ x then 0 else 2
  right _ := 1
  left_le _ := by split <;> decide
  right_le _ := by decide
  left_even _ := by split <;> decide
  right_odd _ := rfl
  left_mono := by
    intro i j e
    have := f.toOrderHom.monotone e
    dsimp
    split <;> split <;> omega
  right_mono := monotone_const
  lr i j e := (show f.toOrderHom i ≤ x by split at e <;> omega).trans (p j)
  rl i j e := (q j).trans ((h i).resolve_left (by intro he; simp [he] at e))

theorem linked_gap (x y : Fin (K.len+1)) (h : ∀ i, f.toOrderHom i ≤ x ∨ y ≤ f.toOrderHom i)
    (p : x ≤ g.toOrderHom ⊥) (q : g.toOrderHom ⊤ ≤ y) : Linked 2 f g :=
  Or.inl ⟨gapBlocks x y h (fun _ => p.trans (g.toOrderHom.monotone bot_le))
    (fun _ => (g.toOrderHom.monotone le_top).trans q)⟩

theorem cutoff_mono (h : m ≤ n) : cutoff m ≤ cutoff n := by
  unfold cutoff
  split <;> split <;> omega

theorem GroupCommutativeTo.mono {A : CosimplicialObject GrpCat.{u}}
    (h : GroupCommutativeTo n A) (e : m ≤ n) : GroupCommutativeTo m A :=
  fun _ _ k => h _ _ (k.mono (cutoff_mono e))

theorem GroupCommutativeTo.commute {A : CosimplicialObject GrpCat.{u}}
    (h : GroupCommutativeTo n A) (e : m+1 ≤ cutoff n) (x y : A.obj ⦋m⦌) :
    Commute x y := by
  have k := h (𝟙 ⦋m⦌) (𝟙 ⦋m⦌) (linked_of_length e) x y
  rwa [A.map_id, GrpCat.id_apply, GrpCat.id_apply] at k

/-- Proposition 2(1). -/
theorem below_commute {A : CosimplicialObject GrpCat.{u}} (h : GroupCommutativeTo n A)
    (e : m < n) (x y : A.obj ⦋m⦌) : Commute x y :=
  GroupCommutativeTo.commute h (by unfold cutoff; split <;> omega) x y

end CatLib.Cosimplicial
