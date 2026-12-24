/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:55:54 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.SyzygyClass
public import CatLib.CategoryTheory.Homological.Bar.ResolutionIndependence

/-! # Truncating a relative projective resolution

The tail beginning at degree `m` resolves the m-th syzygy.
Its differentials in positive degree are definitionally the
original differentials.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Abelian C] (P : Augmented C)

def tailObj (m : ℕ) : ℕ → C
  | 0 => P.syzygy m
  | n+1 => P.obj (m+n+1)

def tailDifferential (m : ℕ) : (n : ℕ) → P.tailObj m (n+1) ⟶ P.tailObj m n
  | 0 => P.project m
  | n+1 => P.d (m+n+1)

/-- The tail resolution of the m-th syzygy. -/
def tail (m : ℕ) : Augmented C where
  obj := P.tailObj m
  d := P.tailDifferential m
  square n := by
    cases n with
    | zero => exact P.d_project m
    | succ n => exact P.square (m+n+1)

/-- The comparison diagram for the universal cocycle has identity maps. -/
def tailLift (m : ℕ) : P.Lifting (P.tail m) m (P.project m) where
  map _ := 𝟙 _
  start := id_comp _
  step _ := (comp_id _).trans (id_comp _).symm

variable {P} {D : Type*} [Category* D] {U : C ⥤ D} (hP : P.Resolves U)

variable [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]

include hP in
theorem Resolves.tail (m : ℕ) : (P.tail m).Resolves U where
  projective n := hP.projective (m+n)
  epi := hP.epi_project m
  allowable n := by
    cases n with
    | zero =>
      let := hP.split_project m
      exact ⟨section_ (U.map (P.project m)),
        show U.map (P.project m) ≫ _ ≫ U.map (P.project m) = U.map (P.project m)
          by rw [IsSplitEpi.id, comp_id]⟩
    | succ n => exact hP.allowable (m+n+1)
  exact n := by
    cases n with
    | zero => exact hP.tail_exact m
    | succ n => exact hP.exact (m+n+1)

end CatLib.Augmented
