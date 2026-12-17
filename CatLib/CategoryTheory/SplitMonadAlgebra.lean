/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:48:28 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Retract

/-! # Splitting an algebra endomorphism on its carrier

If `p` is an endomorphism of a monad algebra `(N,a)` and its carrier splits
as `p = i r`, the image carries the algebra structure `r a T(i)`. Both
maps of the splitting are algebra maps.
-/

@[expose] public section
namespace CatLib.MonadAlgebras
open CategoryTheory
variable {C : Type*} [Category* C] {T : Monad C} {N : T.Algebra} {X : C}
  (p : N ⟶ N) (i : X ⟶ N.A) (r : N.A ⟶ X) (ir : i ≫ r = 𝟙 X) (ri : r ≫ i = p.f)
include p i r ir ri

/-- The image action makes the inclusion an intertwiner, `i a_X = a_N T(i)`. -/
theorem split_action_inclusion : (T.map i ≫ N.a ≫ r) ≫ i = T.map i ≫ N.a := by
  have ip : i ≫ p.f = i := by rw [← ri, ← Category.assoc, ir, Category.id_comp]
  simp only [Category.assoc, ri, ← p.h, ← Functor.map_comp_assoc, ip]

/-- The image action on `X` is `T(X) → T(N) → N → X`. -/
def splitAlgebra : T.Algebra where
  A := X
  a := T.map i ≫ N.a ≫ r
  unit := by
    rw [← T.η.naturality_assoc]
    simpa only [Functor.id_map, Monad.Algebra.unit_assoc, Category.id_comp] using ir
  assoc := by
    let : IsSplitMono i := ⟨⟨r, ir⟩⟩
    let a := T.map i ≫ N.a ≫ r
    have w : a ≫ i = T.map i ≫ N.a := split_action_inclusion p i r ir ri
    apply (cancel_mono i).mp
    change (T.μ.app X ≫ a) ≫ i = (T.map a ≫ a) ≫ i
    rw [Category.assoc (T.μ.app X) a i, Category.assoc (T.map a) a i, w,
      ← T.μ.naturality_assoc, ← Functor.map_comp_assoc, w,
      Functor.map_comp, Category.assoc, N.assoc]
    rfl

/-- Both projections of the carrier splitting lift to a retract of algebras. -/
def splitRetract : Retract (splitAlgebra p i r ir ri) N where
  i := ⟨i, (split_action_inclusion p i r ir ri).symm⟩
  r := ⟨r, by
    change T.map r ≫ T.map i ≫ N.a ≫ r = _
    rw [← Functor.map_comp_assoc, ri, p.h_assoc, ← ri, Category.assoc, ir, Category.comp_id]
    rfl⟩
  retract := Monad.Algebra.Hom.ext ir

end CatLib.MonadAlgebras
