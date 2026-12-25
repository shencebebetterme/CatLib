/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:22:34 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Linking

/-! # Mixed degrees in the linking condition

Davydov tests pairs of maps with a common source. Precomposing with split
epimorphisms from a longer simplex recovers pairs with arbitrary sources.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {I J K P Q : SimplexCategory} {r n : ℕ} {f : I ⟶ K} {g : J ⟶ K}

/-- Precomposition only discards values. -/
def Blocks.precomp (x : Blocks r f g) (a : P ⟶ I) (b : Q ⟶ J) :
    Blocks r (a ≫ f) (b ≫ g) where
  left := x.left
  right := x.right
  left_le i := x.left_le (a.toOrderHom i)
  right_le j := x.right_le (b.toOrderHom j)
  left_even i := x.left_even (a.toOrderHom i)
  right_odd j := x.right_odd (b.toOrderHom j)
  left_mono := x.left_mono.comp a.toOrderHom.monotone
  right_mono := x.right_mono.comp b.toOrderHom.monotone
  lr i j := x.lr (a.toOrderHom i) (b.toOrderHom j)
  rl i j := x.rl (a.toOrderHom i) (b.toOrderHom j)

theorem Linked.precomp (h : Linked r f g) (a : P ⟶ I) (b : Q ⟶ J) :
    Linked r (a ≫ f) (b ≫ g) :=
  h.imp (Nonempty.map fun x => x.precomp a b) (Nonempty.map fun x => x.precomp b a)

/-- Retract onto the initial segment. -/
theorem retract_initial (h : I.len ≤ J.len) :
    ∃ (a : I ⟶ J) (b : J ⟶ I), a ≫ b = 𝟙 I := by
  let a : I ⟶ J := SimplexCategory.Hom.mk
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ e => e⟩
  let b : J ⟶ I := SimplexCategory.Hom.mk
    ⟨fun j => ⟨min j.val I.len, by omega⟩, fun _ _ e => min_le_min_right I.len (Fin.le_def.mp e)⟩
  refine ⟨a,b,SimplexCategory.Hom.ext _ _ ?_⟩
  ext i
  change min i.val I.len = i.val
  omega

/-- Maps with different sources may be used directly. -/
theorem GroupCommutativeTo.mixed {A : CosimplicialObject GrpCat.{u}}
    (h : GroupCommutativeTo n A) (e : Linked (cutoff n) f g) (x : A.obj I) (y : A.obj J) :
    Commute (A.map f x) (A.map g y) := by
  let T := ⦋I.len + J.len⦌
  obtain ⟨a,b,k⟩ := retract_initial (I := I) (J := T) (by simp [T])
  obtain ⟨c,d,l⟩ := retract_initial (I := J) (J := T) (by simp [T])
  have ha : A.map (b ≫ f) (A.map a x) = A.map f x := by
    change (A.map a ≫ A.map (b ≫ f)) x = _
    rw [← A.map_comp, ← Category.assoc, k, Category.id_comp]
  have hb : A.map (d ≫ g) (A.map c y) = A.map g y := by
    change (A.map c ≫ A.map (d ≫ g)) y = _
    rw [← A.map_comp, ← Category.assoc, l, Category.id_comp]
  rw [← ha, ← hb]
  exact h _ _ (e.precomp b d) _ _

end CatLib.Cosimplicial
