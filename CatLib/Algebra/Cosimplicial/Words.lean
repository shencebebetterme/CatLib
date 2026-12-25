/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:17:03 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Units
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Cosimplicial words in a monoid

A word labels the gaps of a finite ordinal by elements of a monoid. Index
the gaps by binary monotone maps and assign 1 to constant maps. This makes
all cosimplicial maps precomposition, including the degeneracies.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type u} [CommRing R]

namespace Words
variable (M : Type v) [Monoid M]

/-- A cut including the two ends. -/
abbrev Cut (I : SimplexCategory) := Fin (I.len+1) →o Fin 2

/-- The product monoid of labels with trivial exterior labels. -/
def labels (I : SimplexCategory) : Submonoid (Cut I → M) where
  carrier := {x | ∀ t, t ⊥ = t ⊤ → x t = 1}
  one_mem' _ _ := rfl
  mul_mem' {x y} hx hy t h := by rw [Pi.mul_apply, hx t h, hy t h, one_mul]

variable {M} {I J K : SimplexCategory}

/-- Repeat letters on a larger interval and use the identity outside. -/
def expand (f : I ⟶ J) : labels M I →* labels M J where
  toFun x := ⟨fun t => x.val (t.comp f.toOrderHom), fun t h => by
    apply x.property
    exact le_antisymm
      (t.monotone (f.toOrderHom.monotone bot_le))
      ((t.monotone le_top).trans (h.ge.trans (t.monotone bot_le)))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem expand_comp (f : I ⟶ J) (g : J ⟶ K) (x : labels M I) :
    expand (f ≫ g) x = expand g (expand f x) := rfl

theorem expand_commute {f : I ⟶ K} {g : J ⟶ K}
    (h : f.toOrderHom ⊤ ≤ g.toOrderHom ⊥) (x : labels M I) (y : labels M J) :
    Commute (expand f x) (expand g y) := by
  apply Subtype.ext
  funext t
  change x.val (t.comp f.toOrderHom) * y.val (t.comp g.toOrderHom) =
    y.val (t.comp g.toOrderHom) * x.val (t.comp f.toOrderHom)
  have hs := t.monotone h
  have hf := t.monotone (f.toOrderHom.monotone (bot_le : (⊥ : Fin (I.len+1)) ≤ ⊤))
  have hg := t.monotone (g.toOrderHom.monotone (bot_le : (⊥ : Fin (J.len+1)) ≤ ⊤))
  by_cases he : t (f.toOrderHom ⊥) = t (f.toOrderHom ⊤)
  · rw [x.property _ he, one_mul, mul_one]
  · have hk : t (g.toOrderHom ⊥) = t (g.toOrderHom ⊤) := by omega
    rw [y.property _ hk, one_mul, mul_one]

open MonoidAlgebra

variable (R M)

/-- The cosimplicial algebra of the monoid bialgebra. -/
def algebra : CosimplicialObject (AlgCat.{max u v} R) where
  obj I := AlgCat.of R (MonoidAlgebra R (labels M I))
  map f := AlgCat.ofHom (mapDomainAlgHom R R (expand f))
  map_id I := by
    refine AlgCat.hom_ext _ (AlgHom.ext fun x => ?_)
    change mapDomain (expand (𝟙 I)) x = x
    induction x using induction_linear with
    | zero => rw [mapDomain_zero]
    | add x y hx hy => rw [mapDomain_add, hx, hy]
    | single m r => rw [mapDomain_single]; rfl
  map_comp f g := by
    refine AlgCat.hom_ext _ (AlgHom.ext fun x => ?_)
    change mapDomain (expand (f ≫ g)) x = mapDomain (expand g) (mapDomain (expand f) x)
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [mapDomain_add, hx, hy, mapDomain_add, mapDomain_add]
    | single m r => rw [mapDomain_single, mapDomain_single, mapDomain_single, expand_comp]

theorem algebra_single (f : I ⟶ J) (x : labels M I) (r : R) :
    (algebra R M).map f (single x r) = single (expand f x) r :=
  mapDomain_single

end Words

namespace Words
open MonoidAlgebra
variable (R) (M : Type v) [Monoid M]

theorem commute {I J K : SimplexCategory} (f : I ⟶ K) (g : J ⟶ K)
    (h : f.toOrderHom ⊤ ≤ g.toOrderHom ⊥)
    (x : MonoidAlgebra R (labels M I)) (y : MonoidAlgebra R (labels M J)) :
    Commute ((algebra R M).map f x) ((algebra R M).map g y) := by
  induction x using induction_linear with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | single a r =>
    induction y using induction_linear with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add c d hc hd => rw [map_add]; exact hc.add_right hd
    | single c s =>
      rw [algebra_single, algebra_single]
      exact single_commute_single (expand_commute h a c) (Commute.all r s)

/-- One-commutativity for the cosimplicial algebra of any monoid. -/
theorem one_commutative : CommutativeTo 1 (algebra R M) := by
  intro I K f g h x y
  rcases linked_one_iff.mp h with e | e
  · exact commute R M f g e x y
  · exact (commute R M g f e y x).symm

end Words

end CatLib.Cosimplicial
