/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:40:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildTuples

/-! # Dinaturality tested one tensor factor at a time

A step is a morphism in a single argument of a tuple, fixing all other
arguments. Such steps generate the product category. Testing the two legs
of each step recovers precisely the universal coefficient relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.Words
open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v l d
local notation "Word" => DavydovYetter.Multilinear.Word

/-- An arrow in a single component of an ordered tuple. -/
inductive Step (D : Type d) [Category.{v} D] : {n : ℕ} → Word D n → Word D n → Type (max d v)
  | head {n : ℕ} {X Y : D} (g : X ⟶ Y) (s : Word D n) : Step D (n := n+1) (X,s) (Y,s)
  | tail {n : ℕ} {x y : Word D n} (Z : D) (g : Step D x y) : Step D (n := n+1) (Z,x) (Z,y)

section
variable {k : Type l} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E] [MonoidalCategory E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C D E) (V : Dᵒᵖ ⥤ C)

local notation "P" => diagonalProduct T V
local notation "K" => fun Y : D => T.tensor.obj.obj (V.obj (op Y),Y)

namespace Step

/-- The mixed term where the dinaturality relation is tested. -/
def test {n : ℕ} {x y : Word D n} (q : Step D x y) : E := by
  induction q with
  | @head n X Y g s => exact T.tensor.obj.obj (V.obj (op Y),X) ⊗ P n s
  | tail X q ih => exact K X ⊗ ih

/-- Move the arrow through the contravariant component. -/
def source {n : ℕ} {x y : Word D n} (q : Step D x y) : q.test T V ⟶ P n x := by
  induction q with
  | head g s => exact T.tensor.obj.map (V.map g.op ×ₘ 𝟙 _) ▷ P _ s
  | tail X q ih => exact K X ◁ ih

/-- Move the arrow through the covariant component. -/
def target {n : ℕ} {x y : Word D n} (q : Step D x y) : q.test T V ⟶ P n y := by
  induction q with
  | head g s => exact T.tensor.obj.map (𝟙 _ ×ₘ g) ▷ P _ s
  | tail X q ih => exact K X ◁ ih

end Step
variable {T V} {B : Type*} [Category* B] {Z : B}

private theorem components_pre (n : ℕ) {L R : E ⥤ B} (a : L ⟶ R) (f : Family Z T V n R)
    (w : Word D n) : components Z n L (pre n a f) w = a.app (P n w) ≫ components Z n R f w := by
  induction n generalizing L R with
  | zero => cases w; rfl
  | succ n ih => exact ih (Functor.whiskerLeft (tensorLeft (K w.1)) a) (f w.1) w.2

/-- The recursive coefficient relations are equivalent to dinaturality on every step. -/
theorem compatible_iff_steps (n : ℕ) (L : E ⥤ B) (b : Family Z T V n L) :
    Compatible n b ↔ ∀ {x y : Word D n} (q : Step D x y),
      L.map (q.target T V) ≫ components Z n L b y = L.map (q.source T V) ≫ components Z n L b x := by
  induction n generalizing L with
  | zero =>
    constructor
    · intro _ x y q
      cases q
    · intro _
      trivial
  | succ n ih =>
    constructor
    · intro hb x y q
      cases q with
      | head g s =>
        have eq := congrArg (fun z => components Z n _ z s) (hb.2 g)
        simp only [components_pre] at eq
        exact eq
      | tail X q => exact (ih _ (b X)).mp (hb.1 X) q
    · intro hb
      refine ⟨fun Y => (ih _ (b Y)).mpr (fun q => hb (.tail Y q)), ?_⟩
      intro Y Y' g
      apply (components Z n _).injective
      funext s
      simp only [components_pre]
      exact hb (.head g s)

end
end CatLib.InternalHochschild.Words
