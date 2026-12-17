/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:59:36 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.FusionRing.Table.Laws
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! # From the path graph tensor rule to all multiplicities

If tensoring by label one acts by the path graph on a list of objects,
associativity determines all products by the Chebyshev recurrence.
We test each identity on Hom out of an arbitrary object after any additive
endofunctor. This allows whiskering by the generator in the inductive step
and detects constituents outside the given family.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.PathRule
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : ℕ}

variable (t : FusionTable (k+1)) (ht : t.Laws 0 id)
  (one : ∀ (hk : 0 < k) (b c : Fin (k+1)), t ⟨1, Nat.succ_lt_succ hk⟩ b c =
    if c.val + 1 = b.val ∨ b.val + 1 = c.val then 1 else 0)

include one in
private theorem interior_sum (n : ℕ) (hn : n+2 ≤ k) (f : Fin (k+1) → ℕ) :
    ∑ j, t ⟨1, by omega⟩ ⟨n+1, by omega⟩ j * f j =
      f ⟨n, by omega⟩ + f ⟨n+2, by omega⟩ := by
  let a : Fin (k+1) := ⟨n, by omega⟩
  let b : Fin (k+1) := ⟨n+2, by omega⟩
  have h (j : Fin (k+1)) : t ⟨1, by omega⟩ ⟨n+1, by omega⟩ j =
      (if a = j then 1 else 0) + (if b = j then 1 else 0) := by
    rw [one (by omega)]
    simp only [a, b, Fin.ext_iff]
    split_ifs <;> omega
  simp only [h, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, a, b]

include one in
private theorem wall_sum (hk : 0 < k) (f : Fin (k+1) → ℕ) :
    ∑ j, t ⟨1, by omega⟩ ⟨k, by omega⟩ j * f j = f ⟨k-1, by omega⟩ := by
  have h (j : Fin (k+1)) : t ⟨1, by omega⟩ ⟨k, by omega⟩ j =
      if (⟨k-1, by omega⟩ : Fin (k+1)) = j then 1 else 0 := by
    rw [one hk]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  simp [h]

include ht one in
private theorem chebyshev (n : ℕ) (hn : n+2 ≤ k) (b : Fin (k+1)) (f : Fin (k+1) → ℕ) :
    ∑ j, t ⟨n+1, by omega⟩ b j * ∑ l, t ⟨1, by omega⟩ j l * f l =
      (∑ l, t ⟨n, by omega⟩ b l * f l) + ∑ l, t ⟨n+2, by omega⟩ b l * f l := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul, ← ht.assoc, interior_sum t one n hn (fun j => t j b l), add_mul]

section Category
variable (K : Type*) [Field K] {C : Type*} [Category* C] [Abelian C] [Linear K C]
  [LocallyFinite K C] (Z : C)

private def homBiprodEquiv (X Y : C) :
    (Z ⟶ X ⊞ Y) ≃ₗ[K] (Z ⟶ X) × (Z ⟶ Y) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  left_inv f := by ext <;> simp
  right_inv f := by simp
  map_add' f g := by simp
  map_smul' a f := by simp

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

private theorem finrank_sum (F : C ⥤ C) [F.Additive] {X Y W : C} (e : W ≅ X ⊞ Y) :
    Module.finrank K (Z ⟶ F.obj W) =
      Module.finrank K (Z ⟶ F.obj X) + Module.finrank K (Z ⟶ F.obj Y) :=
  ((Linear.homCongr K (Iso.refl Z) (F.mapIso e ≪≫ F.mapBiprod X Y)).trans
    (homBiprodEquiv K Z _ _)).finrank_eq.trans Module.finrank_prod

variable [MonoidalCategory C] (V : Fin (k+1) → C) (unit : V 0 ≅ 𝟙_ C)
  (interior : ∀ (hk : 0 < k) (n : ℕ) (hn : n+2 ≤ k),
    Nonempty (V ⟨1, Nat.succ_lt_succ hk⟩ ⊗ V ⟨n+1, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ ≅
      V ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le (Nat.le_of_succ_le hn))⟩ ⊞
      V ⟨n+2, Nat.lt_succ_of_le hn⟩))
  (wall : ∀ (hk : 0 < k),
    Nonempty (V ⟨1, Nat.succ_lt_succ hk⟩ ⊗ V ⟨k, Nat.lt_succ_self k⟩ ≅
      V ⟨k-1, Nat.lt_succ_of_le (Nat.sub_le k 1)⟩))

include ht one unit interior wall

private theorem finrank_one (hk : 0 < k) (b : Fin (k+1)) (F : C ⥤ C) [F.Additive] :
    Module.finrank K (Z ⟶ F.obj (V ⟨1, by omega⟩ ⊗ V b)) =
      ∑ j, t ⟨1, by omega⟩ b j * Module.finrank K (Z ⟶ F.obj (V j)) := by
  rcases b with ⟨_ | n, hn⟩
  · simp only [show (⟨0, hn⟩ : Fin (k+1)) = 0 from rfl, ht.rightUnit, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (Linear.homCongr K (Iso.refl Z)
      (F.mapIso (whiskerLeftIso _ unit ≪≫ ρ_ _))).finrank_eq
  · by_cases h : n+2 ≤ k
    · rw [interior_sum t one n h]
      exact finrank_sum K Z F (interior hk n h).some
    · have e : (⟨n+1, hn⟩ : Fin (k+1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e, wall_sum t one hk]
      exact (Linear.homCongr K (Iso.refl Z) (F.mapIso (wall hk).some)).finrank_eq

variable [MonoidalPreadditive C]

/-- A path graph rule implies the entire multiplication table, tested by
arbitrary Hom spaces. No completeness of the list of simples is required. -/
theorem finrank_map (a b : Fin (k+1)) (F : C ⥤ C) [F.Additive] :
    Module.finrank K (Z ⟶ F.obj (V a ⊗ V b)) =
      ∑ j, t a b j * Module.finrank K (Z ⟶ F.obj (V j)) := by
  obtain ⟨a,ha⟩ := a
  induction a using Nat.strong_induction_on generalizing F with
  | h a ih =>
    match a with
    | 0 =>
      simp only [show (⟨0, ha⟩ : Fin (k+1)) = 0 from rfl, ht.leftUnit, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact (Linear.homCongr K (Iso.refl Z)
        (F.mapIso (whiskerRightIso unit _ ≪≫ λ_ _))).finrank_eq
    | 1 => exact finrank_one t ht one K Z V unit interior wall (by omega) b F
    | n+2 =>
      have hn : n+2 ≤ k := by omega
      let x : Fin (k+1) := ⟨1, by omega⟩
      let y : Fin (k+1) := ⟨n+1, by omega⟩
      have e := (Linear.homCongr K (Iso.refl Z)
        (F.mapIso (α_ (V x) (V y) (V b)))).finrank_eq
      have p := finrank_sum K Z (tensorRight (V b) ⋙ F) (interior (by omega) n hn).some
      have q := ih (n+1) (by omega) (tensorLeft (V x) ⋙ F) (by omega)
      have r := ih n (by omega) F (by omega)
      dsimp only [Functor.comp_obj, tensorLeft, tensorRight, x, y, curriedTensor,
        Functor.flip] at e p q
      simp_rw [finrank_one t ht one K Z V unit interior wall (by omega)] at q
      rw [chebyshev t ht one n hn] at q
      rw [r] at p
      exact Nat.add_left_cancel (p.symm.trans (e.trans q))

include K in
/-- The path rule excludes extra constituents of tensor products, even if
the ambient category has infinitely many other simple classes. -/
theorem support (S : Set (SimpleClass C)) (hV : ∀ i, simpleSupport S (V i))
    (a b : Fin (k+1)) : simpleSupport S (V a ⊗ V b) := by
  rintro i ⟨f,hf⟩
  by_contra h
  have z (j : Fin (k+1)) : Module.finrank K (i.rep ⟶ V j) = 0 := by
    by_contra hn
    obtain ⟨g,hg⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp
      (Nat.pos_of_ne_zero hn)
    exact h (hV j i ⟨g,hg⟩)
  let : Nontrivial (i.rep ⟶ V a ⊗ V b) := nontrivial_of_ne _ _ hf
  apply (Module.finrank_pos (R := K) (M := i.rep ⟶ V a ⊗ V b)).ne'
  simpa only [Functor.id_obj, z, mul_zero, Finset.sum_const_zero] using
    finrank_map t ht one K i.rep V unit interior wall a b (𝟭 C)

/-- For pairwise nonisomorphic simple labels, these are the actual fusion
multiplicities over any algebraically closed ground field. -/
theorem finrank [IsAlgClosed K] [∀ j, Simple (V j)]
    (inj : Function.Injective (fun i => SimpleClass.of (V i))) (a b c : Fin (k+1)) :
    Module.finrank K (V c ⟶ V a ⊗ V b) = t a b c := by
  have z (j : Fin (k+1)) : Module.finrank K (V c ⟶ V j) =
      if c = j then 1 else 0 := by
    rw [finrank_hom_simple_simple K, ← SimpleClass.of_eq_iff, inj.eq_iff]
    split <;> simp_all only
  simpa only [Functor.id_obj, z, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using finrank_map t ht one K (V c) V unit interior wall a b (𝟭 C)

end Category
end CatLib.FusionTable.PathRule
