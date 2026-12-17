/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Path
public import CatLib.FusionCategory.AlgebraBlocks
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Elementary interchange in the regular bimodule

Each left path inclusion has a row of coefficients after a right generator
passes through it. The projections have the inverse coefficients. The
product construction below derives both formulas for arbitrary words from
the corresponding pair of formulas on single edges.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path
open CategoryTheory MonoidalCategory MonoidalPreadditive Actions
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

def val (x : Z) : ℂ := x.a + x.b * ((φ : ℂ)-1)

theorem val_mul (x y : Z) : val (Z.mul x y) = val x * val y := by
  have hp : (φ : ℂ)^2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  simp only [val,Z.mul,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination -((x.b : ℂ)*y.b) * hp

def pool {α β : Type*} [AddMonoid β] (l : List α) (f : α → β) := (l.map f).sum

theorem pool_map {α β γ : Type*} [AddMonoid β] [AddMonoid γ] (f : β → γ)
    (z : f 0 = 0) (a : ∀ x y, f (x+y) = f x + f y)
    (l : List α) (g : α → β) : f (pool l g) = pool l (fun i => f (g i)) := by
  induction l with
  | nil => exact z
  | cons x l ih =>
    simp only [pool,List.map_cons,List.sum_cons] at ih ⊢
    rw [a,ih]

theorem pool_eq {α β : Type*} [AddMonoid β] {l : List α} {f g : α → β}
    (h : ∀ i ∈ l, f i = g i) : pool l f = pool l g :=
  congrArg List.sum (List.map_congr_left h)

theorem pool_flat {α β γ : Type*} [AddMonoid γ]
    (l : List α) (m : α → List β) (g : β → γ) :
    pool (l.flatMap m) g = pool l (fun i => pool (m i) g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [pool,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

theorem pool_pair {α β γ δ : Type*} [AddMonoid δ]
    (l : List α) (m : α → List β) (f : α → β → γ) (g : γ → δ) :
    pool (l.flatMap fun i => (m i).map (f i)) g = pool l (fun i => pool (m i) fun j => g (f i j)) := by
  rw [pool_flat]
  simp only [pool,List.map_map,Function.comp_def]

theorem val_accum {α : Type*} (l : List α) (f : α → Z) :
    val (accum l f) = pool l (fun i => val (f i)) := by
  induction l with
  | nil => simp [pool,accum,val,Z.zero]
  | cons i l ih =>
    have a (x y : Z) : val (Z.add x y) = val x + val y := by
      simp only [val,Z.add,Int.cast_add]; ring
    simp only [pool,accum,List.map_cons,List.sum_cons,List.foldr_cons] at ih ⊢
    rw [a,ih]

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The right-edge splittings and the labels of the simple objects. -/
structure Model (C : Type*) [Category* C] [FusionCategory ℂ C] where
  V : Label → C
  gen : Color → C
  simple : ∀ x, Simple (V x)
  apart : ∀ x y, x ≠ y → ∀ f : V x ⟶ V y, f = 0
  unit : V 0 ≅ 𝟙_ C
  rin : ∀ r x y, V y ⟶ V x ⊗ gen r
  rout : ∀ r x y, V x ⊗ gen r ⟶ V y
  split : ∀ r x y, rgt r x y → rin r x y ≫ rout r x y = 𝟙 _

attribute [local instance] Model.simple

/-- A coefficient rule that multiplies when a right edge moves through
two successive left words. -/
structure Rule where
  value : Bool → Color → Shape → Label → Label → Label → Trail → Term → ℂ
  mul : ∀ (inv : Bool) (r : Color) (a b : Shape) (x x' y' m : Label)
      (p q : Trail) (u v : Term),
    value inv r (.pair a b) x x' y' (.node m p q)
      ⟨v.y,.node u.y v.p u.p, Z.mul u.w v.w⟩ =
      value inv r b x x' m q u * value inv r a u.y m y' p v

def standard : Rule where
  value _ _ _ _ _ _ _ u := val u.w
  mul _ _ _ _ _ _ _ _ _ _ u v := val_mul u.w v.w

/-- Inclusions and projections for a parenthesized word. Only the
single-generator instances will be input. -/
structure Rows (M : Model C) (s : Shape) (A : C) (w : Rule := standard) where
  inc : ∀ x y, Trail → (M.V y ⟶ A ⊗ M.V x)
  proj : ∀ x y, Trail → (A ⊗ M.V x ⟶ M.V y)
  dual : ∀ x y p q, ok s x y p → ok s x y q →
    inc x y p ≫ proj x y q = if p = q then 𝟙 _ else 0
  front : ∀ r x x' y' p, rgt r x x' → ok s x' y' p →
    inc x' y' p ≫ A ◁ M.rin r x x' ≫ (α_ A (M.V x) (M.gen r)).inv =
    pool (slide false r s x x' y' p) (fun u =>
      w.value false r s x x' y' p u • (M.rin r u.y y' ≫ inc x u.y u.p ▷ M.gen r))
  back : ∀ r x x' y' p, rgt r x x' → ok s x' y' p →
    (α_ A (M.V x) (M.gen r)).hom ≫ A ◁ M.rout r x x' ≫ proj x' y' p =
    pool (slide true r s x x' y' p) (fun u =>
      w.value true r s x x' y' p u • (proj x u.y u.p ▷ M.gen r ≫ M.rout r u.y y'))

namespace Rows
variable {M : Model C} {a b : Shape} {A B : C} {w : Rule} (s : Rows M a A w) (t : Rows M b B w)

def pairIn (x y : Label) : Trail → (M.V y ⟶ (A ⊗ B) ⊗ M.V x)
  | .node m p q => s.inc m y p ≫ A ◁ t.inc x m q ≫ (α_ A B (M.V x)).inv
  | .tip => 0

def pairOut (x y : Label) : Trail → ((A ⊗ B) ⊗ M.V x ⟶ M.V y)
  | .node m p q => (α_ A B (M.V x)).hom ≫ A ◁ t.proj x m q ≫ s.proj m y p
  | .tip => 0

theorem pair_dual (x y : Label) (p q₀ : Trail)
    (hp : ok (.pair a b) x y p) (hq : ok (.pair a b) x y q₀) :
    pairIn s t x y p ≫ pairOut s t x y q₀ = if p = q₀ then 𝟙 _ else 0 := by
  cases p with
  | tip => contradiction
  | node m p q =>
    cases q₀ with
    | tip => contradiction
    | node n u v =>
      simp only [ok,Bool.and_eq_true] at hp hq
      rw [pairIn,pairOut,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
        ← Category.assoc (A ◁ _),← MonoidalCategory.whiskerLeft_comp]
      by_cases e : m = n
      · subst n
        rw [t.dual _ _ _ _ hp.1 hq.1]
        by_cases f : q = v
        · subst v
          rw [ite_eq_left rfl,whiskerLeft_id,Category.id_comp,s.dual _ _ _ _ hp.2 hq.2]
          simp
        simp [f]
      rw [M.apart _ _ e (t.inc _ _ _ ≫ _)]
      simp [e]

section
variable {Y T W X G : C}

private theorem front₁ (i : Y ⟶ A ⊗ T) (j : T ⟶ B ⊗ W) (d : W ⟶ X ⊗ G) :
    (i ≫ A ◁ j ≫ (α_ A B W).inv) ≫ (A ⊗ B) ◁ d ≫ (α_ (A ⊗ B) X G).inv =
    i ≫ A ◁ (j ≫ B ◁ d ≫ (α_ B X G).inv) ≫ (α_ A (B ⊗ X) G).inv ≫
      (α_ A B X).inv ▷ G := by monoidal

private theorem front₂ (i : Y ⟶ A ⊗ T) (d : T ⟶ W ⊗ G) (j : W ⟶ B ⊗ X) :
    i ≫ A ◁ (d ≫ j ▷ G) ≫ (α_ A (B ⊗ X) G).inv ≫ (α_ A B X).inv ▷ G =
    (i ≫ A ◁ d ≫ (α_ A W G).inv) ≫ (A ◁ j ≫ (α_ A B X).inv) ▷ G := by monoidal

private theorem back₁ (i : A ⊗ T ⟶ Y) (j : B ⊗ W ⟶ T) (d : X ⊗ G ⟶ W) :
    (α_ (A ⊗ B) X G).hom ≫ (A ⊗ B) ◁ d ≫ ((α_ A B W).hom ≫ A ◁ j ≫ i) =
    (α_ A B X).hom ▷ G ≫ (α_ A (B ⊗ X) G).hom ≫
      A ◁ ((α_ B X G).hom ≫ B ◁ d ≫ j) ≫ i := by monoidal

private theorem back₂ (i : A ⊗ T ⟶ Y) (d : W ⊗ G ⟶ T) (j : B ⊗ X ⟶ W) :
    (α_ A B X).hom ▷ G ≫ (α_ A (B ⊗ X) G).hom ≫ A ◁ (j ▷ G ≫ d) ≫ i =
    ((α_ A B X).hom ≫ A ◁ j) ▷ G ≫ ((α_ A W G).hom ≫ A ◁ d ≫ i) := by monoidal

end

section
variable {α : Type*} {X Y W : C} (l : List α) (f : α → (X ⟶ Y))

theorem pool_comp (g : Y ⟶ W) : pool l f ≫ g = pool l (fun i => f i ≫ g) :=
  pool_map (· ≫ g) (by simp) (fun _ _ => by simp [Preadditive.add_comp]) l f

theorem comp_pool (g : W ⟶ X) : g ≫ pool l f = pool l (fun i => g ≫ f i) :=
  pool_map (g ≫ ·) (by simp) (fun _ _ => by simp [Preadditive.comp_add]) l f

theorem left_pool (g : C) : g ◁ pool l f = pool l (fun i => g ◁ f i) :=
  pool_map (g ◁ ·) (by simp) (fun _ _ => by simp) l f

theorem smul_pool (g : ℂ) : g • pool l f = pool l (fun i => g • f i) :=
  pool_map (g • ·) (smul_zero _) (fun _ _ => smul_add _ _ _) l f

end

/-- Tensor two path presentations. The coefficients on a composite
path are products summed over all possible intermediate vertices. -/
def join : Rows M (.pair a b) (A ⊗ B) w where
  inc := pairIn s t
  proj := pairOut s t
  dual := pair_dual s t
  front := by
    intro r x x' y' z h hz
    cases z with
    | tip => contradiction
    | node m p q =>
      simp only [ok,Bool.and_eq_true] at hz
      rw [pairIn,front₁,t.front _ _ _ _ _ h hz.1,slide,pool_pair,left_pool,pool_comp,comp_pool]
      apply pool_eq
      intro u hu
      have e := (slide_ok _ _ _ _ _ _ _ _ hu).2
      rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,front₂,
        s.front _ _ _ _ _ e hz.2,pool_comp,smul_pool]
      apply pool_eq
      intro v _
      rw [pairIn,w.mul,mul_smul,Linear.smul_comp,comp_whiskerRight,Category.assoc]
      simp only [comp_whiskerRight]
  back := by
    intro r x x' y' z h hz
    cases z with
    | tip => contradiction
    | node m p q =>
      simp only [ok,Bool.and_eq_true] at hz
      rw [pairOut,back₁,t.back _ _ _ _ _ h hz.1,slide,pool_pair,left_pool,pool_comp,comp_pool,
        comp_pool]
      apply pool_eq
      intro u hu
      have e := (slide_ok _ _ _ _ _ _ _ _ hu).2
      rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,Linear.comp_smul,
        back₂,s.back _ _ _ _ _ e hz.2,comp_pool,smul_pool]
      apply pool_eq
      intro v _
      rw [pairOut,w.mul,mul_smul,Linear.comp_smul,comp_whiskerRight]
      simp only [comp_whiskerRight,Category.assoc]

end Rows
end CatLib.MoritaClassification.RankTen.Path
