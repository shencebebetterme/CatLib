/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:19:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FreeColumnBound
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Free columns in a sequence of finite objects

In the graded case a fixed finite collection of columns lands in bounded
degrees. At each step keep only the next finite range of degrees. The
coefficient object therefore grows with the length of the product. A
one-step monomorphism and the local crossing identity suffice to bound the
number of columns, independently of the rate of growth of those objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidCoinvariants ArtinBraid Limits AdjacentRelations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts

namespace ColumnStages
variable {C : Type*} [Category* C] [MonoidalCategory C] {U : C}
    {ι : Type*} {A : ℕ → C} (u : ∀ n, ι → (A n ⟶ U ⊗ A (n+1)))

/-- Extend a product by one more column, increasing the stage. -/
def step {V : C} (n : ℕ) (f : A 0 ⟶ V ⊗ A n) (i : ι) :
    A 0 ⟶ (V ⊗ U) ⊗ A (n+1) :=
  f ≫ V ◁ u n i ≫ (α_ V U (A (n+1))).inv

/-- Iterated products on words read from the right. -/
def products : (n : ℕ) → (Fin n → ι) → (A 0 ⟶ word U n ⊗ A n)
  | 0, _ => (λ_ _).inv
  | n+1, w => step u n (products n (Fin.tail w)) (w 0)

variable [BraidedCategory C]

/-- A negative crossing interchanges consecutive columns. -/
def Exchanges : Prop :=
  ∀ n i j, u n i ≫ U ◁ u (n+1) j ≫ (α_ U U _).inv ≫ (β_ U U).inv ▷ A (n+2) =
    u n j ≫ U ◁ u (n+1) i ≫ (α_ U U _).inv

theorem last_crossing (he : Exchanges u) {V : C} (n : ℕ) (f : A 0 ⟶ V ⊗ A n) (i j : ι) :
    step u (n+1) (step u n f i) j ≫ (lastCrossing U V).inv ▷ A (n+2) =
      step u (n+1) (step u n f j) i := by
  calc
    _ = f ≫ V ◁ (u n i ≫ U ◁ u (n+1) j ≫ (α_ U U _).inv ≫ (β_ U U).inv ▷ A (n+2)) ≫
        (α_ V (U ⊗ U) _).inv ≫ (α_ V U U).inv ▷ A (n+2) := by
      simp only [step, lastCrossing, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
      monoidal
    _ = _ := by rw [he]; unfold step; monoidal

/-- A crossing at depth `i` swaps precisely the two adjacent letters at that depth. -/
theorem products_crossing (he : Exchanges u) (n i : ℕ) (hi : i + 1 < n)
    (w : Fin n → ι) :
    products u n w ≫ (crossing U (𝟙_ C) n i).inv ▷ A n =
      products u n (w ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let s := Equiv.swap (0 : Fin (n + 2)) 1
        have ht : Fin.tail (Fin.tail (w ∘ s)) = Fin.tail (Fin.tail w) := by
          funext j
          change w (s j.succ.succ) = w j.succ.succ
          rw [show s j.succ.succ = j.succ.succ from
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
              change j.succ.succ ≠ (0 : Fin (n + 1)).succ
              exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))]
        change products u (n+2) w ≫ (lastCrossing U _).inv ▷ A (n+2) =
          products u (n+2) (w ∘ s)
        simp only [products, ht, last_crossing u he]
        change step u _ (step u _ _ (w 0)) (w 1) =
          step u _ (step u _ _ (w (s 1))) (w (s 0))
        simp [s]
    | succ i =>
      let a : Fin n := ⟨i, by omega⟩
      let b : Fin n := ⟨i+1, by omega⟩
      let s := Equiv.swap a.succ b.succ
      have ht : Fin.tail (w ∘ s) = Fin.tail w ∘ Equiv.swap a b := by
        funext j
        change w (s j.succ) = w ((Equiv.swap a b j).succ)
        by_cases ha : j = a
        · simp [ha, s]
        by_cases hb : j = b
        · simp [hb, s]
        rw [Equiv.swap_apply_of_ne_of_ne ha hb]
        rw [show s j.succ = j.succ from Equiv.swap_apply_of_ne_of_ne
          (by simpa using ha) (by simpa using hb)]
      have hz : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      change products u (n+1) w ≫ (crossing U (𝟙_ C) n i).inv ▷ U ▷ A (n+1) =
        products u (n+1) (w ∘ s)
      rw [products, products, ht, Function.comp_apply, hz, step, step,
        Category.assoc, Category.assoc, ← associator_inv_naturality_left,
        whisker_exchange_assoc, ← Category.assoc, ih i (by omega)]

omit [BraidedCategory C] in
/-- A splitting at each step gives a simultaneous splitting on every word. -/
theorem split_products [Preadditive C] [MonoidalPreadditive C]
    (hs : ∀ n, ∃ p : ι → (U ⊗ A (n+1) ⟶ A n), (∀ i, u n i ≫ p i = 𝟙 _) ∧
      ∀ i j, i ≠ j → u n i ≫ p j = 0)
    (n : ℕ) : ∃ q : (Fin n → ι) → (word U n ⊗ A n ⟶ A 0),
      (∀ x, products u n x ≫ q x = 𝟙 _) ∧ ∀ x y, x ≠ y → products u n x ≫ q y = 0 := by
  induction n with
  | zero =>
    exact ⟨fun _ => (λ_ _).hom, fun _ => Iso.inv_hom_id _, fun x y h => (h (Subsingleton.elim x y)).elim⟩
  | succ n ih =>
    obtain ⟨q, hq, hq'⟩ := ih
    obtain ⟨p, hp, hp'⟩ := hs n
    refine ⟨fun x => (α_ (word U n) U _).hom ≫ word U n ◁ p (x 0) ≫ q (Fin.tail x), ?_, ?_⟩
    · intro x
      simp only [products, step, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
        hp, whiskerLeft_id, Category.id_comp, hq]
    · intro x y h
      simp only [products, step, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
      by_cases he : x 0 = y 0
      · have ht : Fin.tail x ≠ Fin.tail y := fun eq => h (funext fun i =>
          Fin.cases he (fun j => congrFun eq j) i)
        rw [he, hp, whiskerLeft_id, Category.id_comp, hq' _ _ ht]
      · rw [hp' _ _ he]
        simp

section Fusion
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {U : C} {A : ℕ → C} [Fintype ι] (u : ∀ n, ι → (A n ⟶ U ⊗ A (n+1)))

/-- Lemma 2.1 for a sequence of finite stages. The initial object is the
only stage required to be nonzero. -/
theorem card_le (ha : ¬ IsZero (A 0)) (he : Exchanges u)
    (hm : ∀ n, Mono (biproduct.desc (f := fun _ : ι => A n) (u n))) :
    (Fintype.card ι : ℝ) ≤ fusionFPDim ℂ U := by
  apply card_le_fpDim_of_permutationColumns
  intro n
  have hs (m : ℕ) : ∃ p : ι → (U ⊗ A (m+1) ⟶ A m), (∀ i, u m i ≫ p i = 𝟙 _) ∧
      ∀ i j, i ≠ j → u m i ≫ p j = 0 := by
    let F := fun _ : ι => A m
    let := FusionCategory.projective ℂ (⨁ F)
    let := injective_of_projective (⨁ F)
    let := hm m
    let r := Injective.factorThru (𝟙 (⨁ F)) (biproduct.desc (f := F) (u m))
    have hp (x y : ι) : u m x ≫ r ≫ biproduct.π F y = biproduct.ι F x ≫ biproduct.π F y := by
      rw [← biproduct.ι_desc (f := F) (u m) x, Category.assoc, ← Category.assoc (biproduct.desc _),
        show biproduct.desc (f := F) (u m) ≫ r = 𝟙 _ from Injective.comp_factorThru .., Category.id_comp]
    exact ⟨fun y => r ≫ biproduct.π F y, fun x => (hp x x).trans (biproduct.ι_π_self _ _),
      fun x y h => (hp x y).trans (biproduct.ι_π_ne _ h)⟩
  obtain ⟨q, hq, hq'⟩ := split_products u hs n
  apply HasPermutationColumns.of_split ha (products u n) q hq hq'
  intro i hi
  refine ⟨(crossing U (𝟙_ C) n i).inv, fun x => ?_⟩
  rw [transposition, dite_eq_left hi, products_crossing u he n i hi]

end Fusion

end ColumnStages

end CatLib.Frobenius
