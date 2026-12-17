/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:18:31 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.DavydovYetter

/-!
# Multivariable natural cochains of a monoidal functor

For an input parameter `P`, a left output parameter `R` and right output
coefficient `Q`, an `n`-cochain consists of maps
`(P ⊗ FX₁ ⊗ ⋯ ⊗ FXₙ) ⟶ (R ⊗ FX₁ ⊗ ⋯ ⊗ FXₙ) ⊗ Q`
natural in all `Xᵢ`. Products are associated to the left. The definition
of naturality tests one variable at a time.

The differential consists of the left coefficient crossing, the alternating
sum of adjacent multiplications, and the right coefficient crossing.
The definitions here are independent of resolutions and of semisimplicity.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and
relative homological algebra*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Multilinear
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u

/-- Tuples written in the order in which they are tensored. -/
abbrev Word (C : Type u) : ℕ → Type u := Nat.rec PUnit (fun _ T => C × T)

variable {C : Type u} {D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
    (F : C ⥤ D)

/-- Left-associated product beginning at the parameter `P`. -/
def product : (n : ℕ) → D → Word C n → D
  | 0, P, _ => P
  | n+1, P, w => product n (P ⊗ F.obj w.1) w.2

/-- Families before imposing the naturality equations. -/
abbrev Family (n : ℕ) (P R Q : D) :=
  ∀ w : Word C n, product F n P w ⟶ product F n R w ⊗ Q

variable {F} {n : ℕ} {P R Q P' R' : D}

/-- Fix the first variable, absorbing its value into both parameters. -/
abbrev atHead (t : Family F (n+1) P R Q) (X : C) :
    Family F n (P ⊗ F.obj X) (R ⊗ F.obj X) Q :=
  fun w => t (X, w)

/-- Change the source and target parameters by whiskering through all variables. -/
def change : {n : ℕ} → {P R P' R' : D} → (P' ⟶ P) → (R ⟶ R') →
    Family F n P R Q → Family F n P' R' Q
  | 0, _, _, _, _, a, b, t => fun w => a ≫ t w ≫ b ▷ Q
  | _+1, _, _, _, _, a, b, t => fun w =>
    change (a ▷ F.obj w.1) (b ▷ F.obj w.1) (atHead t w.1) w.2

/-- Naturality in one argument and recursively in all remaining arguments. -/
def Natural : {n : ℕ} → {P R : D} → Family F n P R Q → Prop
  | 0, _, _, _ => True
  | _+1, P, R, t =>
    (∀ X, Natural (atHead t X)) ∧
    ∀ {X Y : C} (f : X ⟶ Y),
      change (P ◁ F.map f) (𝟙 _) (atHead t Y) =
        change (𝟙 _) (R ◁ F.map f) (atHead t X)

/-- Whisker a family by `W` on the left, allowing reassociation of the
two parameters before and after the whiskering. -/
def prepend (W : D) : {n : ℕ} → {P R P' R' : D} → (P' ⟶ W ⊗ P) → (W ⊗ R ⟶ R') →
    Family F n P R Q → Family F n P' R' Q
  | 0, _, R, _, _, a, b, t => fun w => a ≫ W ◁ t w ≫ (α_ W R Q).inv ≫ b ▷ Q
  | _+1, P, R, _, _, a, b, t => fun w =>
    prepend W (a ▷ F.obj w.1 ≫ (α_ W P (F.obj w.1)).hom)
      ((α_ W R (F.obj w.1)).inv ≫ b ▷ F.obj w.1) (atHead t w.1) w.2

section Linear

variable [Preadditive D] (k : Type*) [CommRing k]
    [Linear k D]

@[simp] theorem change_zero (a : P' ⟶ P) (b : R ⟶ R') :
    change a b (0 : Family F n P R Q) = 0 := by
  induction n generalizing P R P' R' with
  | zero => funext w; exact show a ≫ 0 ≫ b ▷ Q = 0 by simp
  | succ n ih =>
    funext w
    exact congrFun (ih (a ▷ F.obj w.1) (b ▷ F.obj w.1)) w.2

theorem change_add (a : P' ⟶ P) (b : R ⟶ R') (s t : Family F n P R Q) :
    change a b (s + t) = change a b s + change a b t := by
  induction n generalizing P R P' R' with
  | zero =>
    funext w
    change a ≫ (s w + t w) ≫ b ▷ Q = a ≫ s w ≫ b ▷ Q + a ≫ t w ≫ b ▷ Q
    simp [Preadditive.add_comp, Preadditive.comp_add]
  | succ n ih =>
    funext w
    exact congrFun (ih (a ▷ F.obj w.1) (b ▷ F.obj w.1) (atHead s w.1) (atHead t w.1)) w.2

theorem change_smul (c : k) (a : P' ⟶ P) (b : R ⟶ R') (t : Family F n P R Q) :
    change a b (c • t) = c • change a b t := by
  induction n generalizing P R P' R' with
  | zero =>
    funext w
    change a ≫ (c • t w) ≫ b ▷ Q = c • (a ≫ t w ≫ b ▷ Q)
    simp
  | succ n ih =>
    funext w
    exact congrFun (ih (a ▷ F.obj w.1) (b ▷ F.obj w.1) (atHead t w.1)) w.2

theorem natural_zero : Natural (0 : Family F n P R Q) := by
  induction n generalizing P R with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun X => ih, fun {X Y} f => ?_⟩
    exact (change_zero _ _).trans (change_zero _ _).symm

theorem Natural.add {s t : Family F n P R Q} (hs : Natural s) (ht : Natural t) :
    Natural (s + t) := by
  induction n generalizing P R with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun X => ih (hs.1 X) (ht.1 X), fun {X Y} f => ?_⟩
    exact (change_add _ _ (atHead s Y) (atHead t Y)).trans
      ((congrArg₂ (· + ·) (hs.2 f) (ht.2 f)).trans (change_add _ _ (atHead s X) (atHead t X)).symm)

theorem Natural.smul (c : k) {t : Family F n P R Q} (ht : Natural t) :
    Natural (c • t) := by
  induction n generalizing P R with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun X => ih (ht.1 X), fun {X Y} f => ?_⟩
    exact (change_smul k c _ _ (atHead t Y)).trans
      ((congrArg (c • ·) (ht.2 f)).trans (change_smul k c _ _ (atHead t X)).symm)

variable (F n P R Q) in
/-- The module of multivariable natural families with the given parameters. -/
def cochains : Submodule k (Family F n P R Q) where
  carrier := {t | Natural t}
  zero_mem' := natural_zero
  add_mem' := Natural.add
  smul_mem' := Natural.smul k

end Linear

variable [MonoidalCategory C] [F.Monoidal] [Preadditive D]

/-- All faces except the first. In positive degree the first two variables
are merged using `μ` and `δ`, and the remaining faces act on the tail. -/
def remaining (B : RelativeCenter F) : {n : ℕ} → {P R : D} → Family F n P R B.1 →
    Family F (n+1) P R B.1
  | 0, _, R, t => fun w => t w.2 ▷ F.obj w.1 ≫ (α_ R B.1 _).hom ≫
    R ◁ (B.2.β w.1).hom ≫ (α_ R _ B.1).inv
  | _+1, P, R, t => fun w =>
    let X := w.1
    let Y := w.2.1
    Sub.sub (change ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y)
        (R ◁ δ F X Y ≫ (α_ R (F.obj X) (F.obj Y)).inv)
        (atHead t (X ⊗ Y)) w.2.2)
      (remaining B (atHead t X) w.2)

/-- The usual Davydov–Yetter alternating sum, with both coefficient crossings.
For unit coefficients the outer faces are `FX₁ ◁ t` and `t ▷ FXₙ₊₁`. -/
def differential (A B : RelativeCenter F) (t : Family F n A.1 (𝟙_ D) B.1) :
    Family F (n+1) A.1 (𝟙_ D) B.1 :=
  fun w => Sub.sub (prepend (F.obj w.1) (A.2.β w.1).hom
    ((ρ_ (F.obj w.1)).hom ≫ (λ_ (F.obj w.1)).inv) t w.2) (remaining B t w)

end CatLib.DavydovYetter.Multilinear
