/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:53:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Symmetrizer
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Symmetrization on both sides

The sum of permutations is invariant under both precomposition and
postcomposition by an adjacent interchange. The two sums obtained by
insertion in `C` and in `Cᵒᵖ` agree when `n!` is invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvolutiveCrossing
open CategoryTheory Preadditive Opposite
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {T : C ⥤ C} (s : InvolutiveCrossing T) (V : C)

/-- Reverse all arrows, retaining the same interchange. -/
def opposite : InvolutiveCrossing T.op where
  swap W := (s.swap W.unop).op
  natural {X Y} f := by
    simpa only [op_comp] using! congrArg Quiver.Hom.op (s.natural f.unop).symm
  square W := by simpa only [op_comp, op_id] using! congrArg Quiver.Hom.op (s.square W.unop)
  braid W := by
    simpa only [op_comp, Category.assoc] using! congrArg Quiver.Hom.op (s.braid W.unop)

/-- Opposite and iteration commute. -/
def powerOp (T : C ⥤ C) (V : C) : ∀ n, power T.op (op V) n ≅ op (power T V n)
  | 0 => Iso.refl _
  | n+1 => T.op.mapIso (powerOp T V n)

theorem swap_powerOp (n : ℕ) :
    s.opposite.swap (power T.op (op V) n) ≫ (powerOp T V (n+2)).hom =
      (powerOp T V (n+2)).hom ≫ (s.swap (power T V n)).op :=
  (s.opposite.natural (powerOp T V n).hom).symm

theorem Adjacent.opposite {n : ℕ} {g} (h : s.Adjacent V n g) :
    s.opposite.Adjacent (op V) n
      ((powerOp T V n).hom ≫ g.op ≫ (powerOp T V n).inv) := by
  induction h with
  | head n =>
    rw [← Category.assoc, ← swap_powerOp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact .head n
  | next h ih =>
    simpa only [powerOp, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp]
      using! Adjacent.next ih

theorem Adjacent.of_opposite {n : ℕ} {g} (h : s.opposite.Adjacent (op V) n g) :
    s.Adjacent V n ((powerOp T V n).inv ≫ g ≫ (powerOp T V n).hom).unop := by
  induction h with
  | head n =>
    rw [swap_powerOp, Iso.inv_hom_id_assoc]
    exact .head n
  | next h ih =>
    simpa only [powerOp, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
      unop_comp, Functor.unop_map] using! Adjacent.next ih

variable [Preadditive C] [T.Additive] (U : C ⥤ C) [U.Additive]

/-- Insertion into a symmetric covector is multiplication by `n+1`. -/
theorem insert_comp (n : ℕ) {Z : C} (f : U.obj (power T V (n+1)) ⟶ Z)
    (hf : ∀ g, s.Adjacent V (n+1) g → U.map g ≫ f = f) :
    U.map (s.insert V n) ≫ f = (n+1) • f := by
  induction n generalizing U with
  | zero => simp only [insert, U.map_id, zero_add, one_smul, Category.id_comp]
  | succ n ih =>
    have e : U.map (T.map (s.insert V n)) ≫ f = (n+1) • f :=
      ih (T ⋙ U) f (fun g hg => hf _ (.next hg))
    rw [insert, U.map_add, U.map_id, U.map_comp, add_comp, Category.id_comp,
      Category.assoc, e, comp_nsmul, hf _ (.head n)]
    exact (add_comm f _).trans (succ_nsmul f (n+1)).symm

/-- A symmetric covector is multiplied by `n!` under the unnormalized sum. -/
theorem sum_comp (n : ℕ) {Z : C} (f : U.obj (power T V n) ⟶ Z)
    (hf : ∀ g, s.Adjacent V n g → U.map g ≫ f = f) :
    U.map (s.sum V n) ≫ f = n.factorial • f := by
  induction n generalizing U with
  | zero => simp [sum]
  | succ n ih =>
    have e : U.map (T.map (s.sum V n)) ≫ f = n.factorial • f :=
      ih (T ⋙ U) f (fun g hg => hf _ (.next hg))
    rw [sum, U.map_comp, Category.assoc, s.insert_comp V U n f hf,
      comp_nsmul, e, smul_smul, Nat.factorial_succ]

section Duality
variable (k : Type*) [Field k] [Linear k C]

/-- A symmetric covector is unchanged by the averaging projector. -/
theorem projector_comp (n : ℕ) (hn : (n.factorial : k) ≠ 0)
    {Z : C} (f : power T V n ⟶ Z) (hf : ∀ g, s.Adjacent V n g → g ≫ f = f) :
    s.projector V k n ≫ f = f := by
  rw [projector, Linear.smul_comp, show s.sum V n ≫ f = _ from s.sum_comp V (𝟭 C) n f hf,
    ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn]

/-- The sum in the opposite category is the transpose of the original sum. -/
theorem sum_opposite (n : ℕ) (hn : (n.factorial : k) ≠ 0) :
    s.opposite.sum (op V) n ≫ (powerOp T V n).hom =
      (powerOp T V n).hom ≫ (s.sum V n).op := by
  let u := powerOp T V n
  let a := s.sum V n
  let b := s.opposite.sum (op V) n
  have l (g) (hg : s.Adjacent V n g) : g ≫ (b ≫ u.hom).unop = (b ≫ u.hom).unop := by
    have e := s.opposite.sum_fixed (op V) n _ (hg.opposite s V)
    have e' := congrArg (· ≫ u.hom) e
    change (b ≫ u.hom ≫ g.op ≫ u.inv) ≫ u.hom = b ≫ u.hom at e'
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc] at e'
    exact congrArg Quiver.Hom.unop e'
  have r (g) (hg : s.opposite.Adjacent (op V) n g) :
      g ≫ u.hom ≫ a.op = u.hom ≫ a.op := by
    have e := congrArg Quiver.Hom.op (s.sum_fixed V n _ (hg.of_opposite s V))
    change (u.inv ≫ g ≫ u.hom) ≫ a.op = a.op at e
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using congrArg (u.hom ≫ ·) e
  have left : a ≫ (b ≫ u.hom).unop = n.factorial • (b ≫ u.hom).unop :=
    s.sum_comp V (𝟭 C) n _ l
  have right : b ≫ u.hom ≫ a.op = n.factorial • (u.hom ≫ a.op) :=
    s.opposite.sum_comp (op V) (𝟭 Cᵒᵖ) n _ r
  rw [← Category.assoc] at right
  have e := congrArg (unopHom _ _) right
  rw [map_nsmul] at e
  have q := left.symm.trans e
  rw [← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k] at q
  have e' := congrArg ((n.factorial : k)⁻¹ • ·) q
  rw [inv_smul_smul₀ hn, inv_smul_smul₀ hn] at e'
  exact congrArg Quiver.Hom.op e'

/-- Adjacent interchanges also act trivially on the input of the projector. -/
theorem fixed_projector (n : ℕ) (hn : (n.factorial : k) ≠ 0) (g) (hg : s.Adjacent V n g) :
    g ≫ s.projector V k n = s.projector V k n := by
  let u := powerOp T V n
  have h := s.opposite.sum_fixed (op V) n _ (hg.opposite s V)
  have e := congrArg (· ≫ u.hom) h
  simp only [u, Category.assoc, Iso.inv_hom_id, Category.comp_id] at e
  rw [← Category.assoc, s.sum_opposite V k n hn, Category.assoc, cancel_epi] at e
  rw [projector, Linear.comp_smul]
  exact congrArg ((n.factorial : k)⁻¹ • ·) (congrArg Quiver.Hom.unop e)

end Duality
end CatLib.InvolutiveCrossing
