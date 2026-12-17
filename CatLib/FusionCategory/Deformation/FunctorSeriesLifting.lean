/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:36:42 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FunctorSeries

/-! # Successive approximation in formal categories

An equation in a series is solved by extending a compatible solution one
coefficient at a time. For a morphism `f` of order at least `n`, its products
in degree `n` only depend on `fₙ` and the other factor's constant term.
In particular a series of morphisms is invertible iff `f₀` is invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.FormalSeries
open CategoryTheory MonoidalCategory MonoidalPreadditive Finset
set_option backward.isDefEq.respectTransparency false

/-- Solve an equation `T(x) = 0` by compatible lifts. The first hypothesis
requires that degree `n` depends only on the coefficients through degree `n`. -/
theorem solve {A B : Type*} [Zero B] (T : (ℕ → A) → ℕ → B) (a : A)
    (congr : ∀ x y, x 0 = a → ∀ n, (∀ i ≤ n, x i = y i) → T x n = T y n)
    (initial : T (fun _ => a) 0 = 0)
    (extend : ∀ x, x 0 = a → ∀ n, (∀ i ≤ n, T x i = 0) →
      ∃ y, (∀ i ≤ n, y i = x i) ∧ T y (n+1) = 0) :
    ∃ x, x 0 = a ∧ ∀ n, T x n = 0 := by
  let P (n : ℕ) := {x : ℕ → A // x 0 = a ∧ ∀ i ≤ n, T x i = 0}
  let first : P 0 := ⟨fun _ => a, rfl, fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using initial⟩
  have step (n : ℕ) (x : P n) : ∃ y : P (n+1), ∀ i ≤ n, y.val i = x.val i := by
    obtain ⟨y, h, hy⟩ := extend _ x.property.1 n x.property.2
    refine ⟨⟨y, (h 0 (Nat.zero_le _)).trans x.property.1, ?_⟩, h⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hl
    · exact hy
    · have hil := Nat.le_of_lt_succ hl
      rw [← congr _ _ x.property.1 i (fun j hj => (h j (hj.trans hil)).symm)]
      exact x.property.2 i hil
  let s : ∀ n, P n := Nat.rec first (fun n x => (step n x).choose)
  have stable (i m : ℕ) (him : i ≤ m) : (s m).val i = (s i).val i := by
    induction m, him using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact ((step m (s m)).choose_spec i h).trans ih
  refine ⟨fun i => (s i).val i, (s 0).property.1, fun n => ?_⟩
  exact (congr _ _ (s n).property.1 n (fun i hi => stable _ _ hi)).symm.trans
    ((s n).property.2 n le_rfl)

variable {D : Type*} [Category* D] [Preadditive D] {W X Y Z : FormalSeries D} {n : ℕ}

/-- Vanishing modulo `tⁿ`. -/
def OrderAtLeast (f : X ⟶ Y) (n : ℕ) : Prop := ∀ i < n, coeff f i = 0

private theorem leading_left {A B E : Type*} [Zero A] [AddCommMonoid E] (m : A → B → E)
    (hm : ∀ b, m 0 b = 0) (f : ℕ → A) (g : ℕ → B) (hf : ∀ i < n, f i = 0) :
    (∑ p ∈ antidiagonal n, m (f p.1) (g p.2)) = m (f n) (g 0) := by
  rw [sum_eq_single_of_mem (n,0) (by simp)]
  intro p hp h
  have hn : p.1 < n := by
    rw [mem_antidiagonal] at hp
    by_contra! hc
    exact h (Prod.ext (by omega) (by omega))
  rw [hf _ hn, hm]

private theorem leading_right {A B E : Type*} [Zero B] [AddCommMonoid E] (m : A → B → E)
    (hm : ∀ a, m a 0 = 0) (f : ℕ → A) (g : ℕ → B) (hg : ∀ i < n, g i = 0) :
    (∑ p ∈ antidiagonal n, m (f p.1) (g p.2)) = m (f 0) (g n) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact leading_left (fun b a => m a b) hm g f hg

theorem OrderAtLeast.comp_coeff {f : X ⟶ Y} (hf : OrderAtLeast f n) (g : Y ⟶ Z) :
    coeff (f ≫ g) n = coeff f n ≫ coeff g 0 :=
  leading_left (fun a b => a ≫ b) (fun _ => Limits.zero_comp) (coeff f) (coeff g) hf

theorem OrderAtLeast.coeff_comp (f : X ⟶ Y) {g : Y ⟶ Z} (hg : OrderAtLeast g n) :
    coeff (f ≫ g) n = coeff f 0 ≫ coeff g n :=
  leading_right (fun a b => a ≫ b) (fun _ => Limits.comp_zero) (coeff f) (coeff g) hg

section Monoidal
variable [MonoidalCategory D] [MonoidalPreadditive D]

theorem OrderAtLeast.tensor_coeff {f : W ⟶ X} (hf : OrderAtLeast f n) (g : Y ⟶ Z) :
    coeff (f ⊗ₘ g) n = coeff f n ⊗ₘ coeff g 0 := by
  rw [FormalSeries.coeff_tensor]
  exact leading_left (fun a b => a ⊗ₘ b) zero_tensor (coeff f) (coeff g) hf

theorem OrderAtLeast.coeff_tensor (f : W ⟶ X) {g : Y ⟶ Z} (hg : OrderAtLeast g n) :
    coeff (f ⊗ₘ g) n = coeff f 0 ⊗ₘ coeff g n := by
  rw [FormalSeries.coeff_tensor]
  exact leading_right (fun a b => a ⊗ₘ b) tensor_zero (coeff f) (coeff g) hg

end Monoidal

/-- A monic constant term implies a monic series, by looking at the
first nonzero coefficient of the difference between two maps. -/
theorem mono_of_coeff_zero (f : X ⟶ Y) [Mono (coeff f 0)] : Mono f where
  right_cancellation := by
    intro W g h e
    apply sub_eq_zero.mp
    ext n
    rw [coeff_zero]
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn : OrderAtLeast (g - h) n := ih
      apply (cancel_mono (coeff f 0)).mp
      rw [← hn.comp_coeff, Preadditive.sub_comp, e, sub_self, coeff_zero, Limits.zero_comp]

/-- A power series of morphisms with invertible constant term is invertible.
We construct the left inverse by successive approximation and cancel `f`. -/
theorem isIso_of_coeff_zero (f : X ⟶ Y) [IsIso (coeff f 0)] : IsIso f := by
  let T (x : ℕ → (Y.obj ⟶ X.obj)) (n : ℕ) :=
    coeff ((ofCoeffs x : Y ⟶ X) ≫ f - 𝟙 Y) n
  have diff (x y : ℕ → (Y.obj ⟶ X.obj)) (n : ℕ) (h : ∀ i < n, x i = y i) :
      T x n - T y n = (x n - y n) ≫ coeff f 0 := by
    have hm : OrderAtLeast ((ofCoeffs x : Y ⟶ X) - ofCoeffs y) n := by
      intro i hi
      exact sub_eq_zero.mpr (h i hi)
    unfold T
    rw [← coeff_sub, sub_sub_sub_cancel_right, ← Preadditive.sub_comp, hm.comp_coeff]
    rfl
  have sol : ∃ x, x 0 = inv (coeff f 0) ∧ ∀ n, T x n = 0 := by
    apply solve
    · intro x y _ n h
      apply sub_eq_zero.mp
      rw [diff _ _ _ (fun i hi => h i hi.le), h n le_rfl, sub_self, Limits.zero_comp]
    · change coeff ((_ : Y ⟶ X) ≫ f - 𝟙 Y) 0 = 0
      rw [coeff_sub, coeff_comp_zero]
      exact sub_eq_zero.mpr (IsIso.inv_hom_id _)
    · intro x _ n _
      let y (i : ℕ) := if i = n+1 then x i - T x i ≫ inv (coeff f 0) else x i
      have hy (i : ℕ) (hi : i ≤ n) : y i = x i := ite_eq_right (by omega)
      refine ⟨y, hy, ?_⟩
      have hd := diff y x (n+1) (fun i hi => hy i (Nat.le_of_lt_succ hi))
      rw [sub_eq_iff_eq_add] at hd
      rw [hd]
      simp [y]
  obtain ⟨x, _, hx⟩ := sol
  have hi : (ofCoeffs x : Y ⟶ X) ≫ f = 𝟙 Y := sub_eq_zero.mp (ext_hom fun n => hx n)
  let := mono_of_coeff_zero f
  exact ⟨⟨ofCoeffs x, by rw [← cancel_mono f, Category.assoc, hi, Category.comp_id,
    Category.id_comp], hi⟩⟩

/-- Invertibility in `D⟦t⟧` is detected by specialization at zero. -/
theorem isIso_iff_coeff_zero (f : X ⟶ Y) : IsIso f ↔ IsIso (coeff f 0) :=
  ⟨fun _ => inferInstanceAs (IsIso ((reduction D).map f)), fun _ => isIso_of_coeff_zero f⟩

end CatLib.FormalSeries
