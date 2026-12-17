/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:50:35 +08:00
-/
module

public import CatLib.TwoCategory.Center.Pull

/-! # Descent from the translation category to a single stabilizer

The arrow from the chosen point to each index with label 1 provides a
natural comparison between the constant-index and identity functors.
The difference of the two triangular faces gives a cochain. Three
applications of the cocycle law on a prism prove its coboundary formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {I J S L M N G H K : Type*} [Monoid G] [Monoid H] [AddCommGroup K]
variable {X Y Z W : Twist I G K L}


variable (o : I) (e : L ≃ M)

/-- Evaluation on just the arrows at `o`. -/
def evaluate : Twist I G K L ⥤ᵖ Twist Unit G K M :=
  pull (fun _ => o) (MonoidHom.id G) e

/-- Repeat a one-object cocycle at every index. -/
def inflate (I : Type*) (e : L ≃ M) : Twist Unit G K M ⥤ᵖ Twist I G K L :=
  pull (fun _ => ()) (MonoidHom.id G) e.symm

/-- Compare the paths `o → i → j` and `o → o → j` with common label `a`. -/
def prism (X : Twist I G K L) : X ⟶ (inflate I e).obj ((evaluate o e).obj X) where
  point := (e.symm_apply_apply _).symm
  cmp i j a := X.cell o i j 1 a - X.cell o o j a 1
  unit i := by rw [X.right, X.left, sub_zero]
  square i j k a b := by
    have h := X.pentagon o i j k 1 a b
    have t := X.pentagon o o j k a 1 b
    have u := X.pentagon o o o k a b 1
    rw [one_mul] at h
    rw [mul_one, one_mul] at t
    rw [mul_one] at u
    change _ = _ + X.cell o o o a b
    linear_combination (norm := abel) -h + t - u

@[simp] theorem prism_loop (X : Twist I G K L) (a : G) :
    (prism o e X).cmp o o a = 0 := by
  change X.cell o o o 1 a - X.cell o o o a 1 = 0
  rw [X.left, X.right, sub_zero]

/-- Explicitly lift an arbitrary transformation at the stabilizer. -/
def extendMap (t : (evaluate o e).obj X ⟶ (evaluate o e).obj Y) : X ⟶ Y :=
  prism o e X ≫ (inflate I e).map t ≫ (prism o e Y).reverse

@[simp] theorem evaluate_extendMap (t : (evaluate o e).obj X ⟶ (evaluate o e).obj Y) :
    (evaluate o e).map (extendMap o e t) = t := by
  apply Gauge.ext
  funext i j a
  cases i
  cases j
  change (prism o e X).cmp o o a + (t.cmp () () a + -(prism o e Y).cmp o o a) = _
  rw [prism_loop, prism_loop, neg_zero, add_zero, zero_add]

/-- A modification at the base point is forced at all other objects by
its naturality on the chosen arrows. -/
def extendChange {f g : X ⟶ Y} (s : (evaluate o e).map f ⟶ (evaluate o e).map g) : f ⟶ g where
  app i := s.app () + g.cmp o i 1 - f.cmp o i 1
  natural i j a := by
    have u := s.natural () () a
    change f.cmp o o a + s.app () = s.app () + g.cmp o o a at u
    have h₁ := f.square o i j 1 a
    have h₂ := f.square o o j a 1
    have h₃ := g.square o i j 1 a
    have h₄ := g.square o o j a 1
    rw [one_mul] at h₁ h₃
    rw [mul_one] at h₂ h₄
    linear_combination (norm := abel) -h₁ + h₂ + h₃ - h₄ + u

/-- The explicit inverse on modification spaces. -/
def modificationEquiv (f g : X ⟶ Y) :
    (f ⟶ g) ≃ ((evaluate o e).map f ⟶ (evaluate o e).map g) where
  toFun := (evaluate o e).map₂
  invFun := extendChange o e
  left_inv s := by
    apply Change.ext
    funext i
    change s.app o + g.cmp o i 1 - f.cmp o i 1 = s.app i
    linear_combination (norm := abel) -s.natural o i 1
  right_inv s := by
    apply Change.ext
    funext i
    cases i
    change s.app () + g.cmp o o 1 - f.cmp o o 1 = s.app ()
    rw [g.unit, f.unit, add_zero, sub_zero]

/-- Restriction is a local equivalence and surjective on objects. -/
instance evaluate_isBiequivalence : IsBiequivalence (evaluate (G := G) (K := K) o e) where
  onHom X Y := {
    full := ⟨fun {f g} s => ⟨extendChange o e s, (modificationEquiv o e f g).apply_symm_apply s⟩⟩
    faithful := ⟨fun {f g _ _} h => (modificationEquiv o e f g).injective h⟩
    essSurj := ⟨fun t => ⟨extendMap o e t, ⟨eqToIso (evaluate_extendMap o e t)⟩⟩⟩ }
  onObjects T := by
    refine ⟨(inflate I e).obj T, ?_⟩
    have h : (evaluate o e).obj ((inflate I e).obj T) = T := by
      apply Twist.ext
      · exact e.apply_symm_apply T.label
      · funext i j k a b
        cases i
        cases j
        cases k
        rfl
    rw [h]
    exact ⟨Bicategory.Equivalence.id _⟩

end CatLib.TwoCategory.HigherCenter
