/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:02:59 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.YonedaLift

/-! # Composition of the explicit bar lifts

The unsigned lifts compose by the comonad identities, including on
cochains that are not cocycles. All casts below only record changes
in the bracketing or order of a sum of natural numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (G : Comonad C)
local notation "∂" => d (Comonad.ε G)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
variable {X Y Z W : C} {m n i : ℕ}

@[reassoc (attr := simp)]
theorem reindex_trans (X : C) (e : m = n) (e' : n = i) :
    reindex G X e ≫ reindex G X e' = reindex G X (e.trans e') := by
  subst m n
  exact id_comp _

theorem extendAt_reindex (e : m = n) (g : T (n+1) X ⟶ Y) :
    extendAt G i m (reindex G X e ≫ g) =
      reindex G X (congrArg (i+·) e) ≫ extendAt G i n g := by
  subst m
  simp only [reindex, eqToHom_refl, id_comp]

@[reassoc]
theorem extendAt_reindex_right (e : n = i) (g : T (m+1) X ⟶ Y) :
    extendAt G n m g ≫ reindex G Y e =
      reindex G X (congrArg (·+m) e) ≫ extendAt G i m g := by
  subst n
  simp only [reindex, eqToHom_refl, id_comp, comp_id]

theorem extendAt_coextend (g : G.obj X ⟶ Y) (f : T (n+1) Y ⟶ Z) :
    extendAt G i n (extendAt G n 0 g ≫ f) =
      extendAt G (i+n) 0 g ≫ extendAt G i n f := by
  cases n with
  | zero =>
    change (P i).map (coextend G (coextend G g ≫ f)) =
      (P i).map (coextend G g) ≫ (P i).map (coextend G f)
    rw [coextend_comp, CategoryTheory.Functor.map_comp]
  | succ n =>
    rw [extendAt_zero, extendAt_zero, extendAt_succ, extendAt_succ]
    exact (extendAt_map G i n (coextend G g) f).symm

theorem extendAt_comp (g : T (m+1) X ⟶ Y) (f : T (n+1) Y ⟶ Z) :
    extendAt G i (n+m) (extendAt G n m g ≫ f) =
      reindex G X (Nat.add_assoc i n m).symm ≫ extendAt G (i+n) m g ≫ extendAt G i n f := by
  induction m generalizing X with
  | zero =>
    erw [extendAt_coextend G (n := n) g f]
    exact (id_comp _).symm
  | succ m ih => exact ih (X := G.obj X) g

variable [Preadditive C] [G.toFunctor.Additive]

theorem extendAt_zsmul (a : ℤ) (g : T (m+1) X ⟶ Y) :
    extendAt G n m (a • g) = a • extendAt G n m g := by
  let l := AddMonoidHom.mk' (extendAt G n m (X := X) (Y := Y))
    (fun x y => by rw [← sub_eq_iff_eq_add, ← extendAt_sub, add_sub_cancel_right])
  exact map_zsmul l a g

omit [G.toFunctor.Additive] in
theorem liftMap_eq (g : T (m+1) X ⟶ Y) :
    liftMap G m g n =
      (-1 : ℤ)^(n*m) • (reindex G X (Nat.add_comm m n) ≫ extendAt G n m g) := rfl

/-- The lift of a product agrees with the composite of the two lifts.
In particular, associativity holds on actual cocycles. -/
theorem liftMap_comp (g : T (m+1) X ⟶ Y) (f : T (n+1) Y ⟶ Z) :
    liftMap G (m+n) (liftMap G m g n ≫ f) i =
      reindex G X (Nat.add_assoc m n i) ≫ liftMap G m g (n+i) ≫ liftMap G n f i := by
  simp only [liftMap_eq, Preadditive.zsmul_comp, assoc, Preadditive.comp_zsmul,
    extendAt_reindex_right_assoc, reindex_trans_assoc, smul_smul, ← pow_add]
  erw [extendAt_zsmul, extendAt_reindex, extendAt_comp, Preadditive.comp_zsmul,
    reindex_trans_assoc, reindex_trans_assoc, smul_smul, ← pow_add,
    show i * (m+n) + n*m = i*n + (n+i)*m by ring]

end CatLib.Bar
