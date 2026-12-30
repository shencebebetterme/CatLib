/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:52:54 +08:00
-/
module

public import CatLib.FusionCategory.Connection.TransportPath

/-! # The transport equation for a pentavalent invariant -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category Limits
variable {k I : Type*} [Field k] [Fintype I] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {V : I → C} {X G : C ⥤ C} {R S : I → I → Prop}
    (b : Basis k V) (h : Vertical V X R) (g : Vertical V G S)

/-- A fivefold translation, ordered from the innermost edge. -/
abbrev five (X : C ⥤ C) := X ⋙ X ⋙ X ⋙ X ⋙ X

def slideFive (χ : G ⋙ X ≅ X ⋙ G) : G ⋙ five X ≅ five X ⋙ G :=
  joinIso χ (joinIso χ (joinIso χ (joinIso χ χ)))

/-- Composition with a length-five path inclusion. -/
def readFive {Z : C} (v i j l r w : I) (f : (five X).obj (V v) ⟶ Z) : V w ⟶ Z :=
  h.into r w ≫ X.map (h.into l r) ≫ (X ⋙ X).map (h.into j l) ≫
    (X ⋙ X ⋙ X).map (h.into i j) ≫ (X ⋙ X ⋙ X ⋙ X).map (h.into v i) ≫ f

/-- A scalar at each closed five-step path, extended by zero. -/
def pentavalent (p : five X ⟶ 𝟭 C) (x i j l r : I) : k :=
  (b.scale x).symm (readFive h x i j l r x (p.app (V x)))

/-- Transport a scalar along the five successive squares. -/
def moveFive (D : I → I → I → I → k) (P : I → I → I → I → I → k)
    (x v i j l r w : I) : k :=
  ∑ a, D x a v i * ∑ b, D a b i j * ∑ c, D b c j l * ∑ d, D c d l r * (D d x r w * P x a b c d)

variable [X.Additive] [X.Linear k] [G.Additive] [G.Linear k] (χ : G ⋙ X ≅ X ⋙ G)
    (p : five X ⟶ 𝟭 C)
    (flat : ∀ Z, p.app (G.obj Z) = (slideFive χ).hom.app Z ≫ G.map (p.app Z))

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private theorem read_move (x v i j l r w : I) (e : S x w) :
    readFive h v i j l r w (move g (slideFive χ) (x := x) (z := x) v w (p.app (V x))) =
      moveFive (cell b h g χ) (pentavalent b h p) x v i j l r w • 𝟙 (V w) := by
  simp only [readFive,slideFive,move_step b h g χ,Preadditive.comp_sum,Linear.comp_smul,
    move_last b h g χ r w e,moveFive,pentavalent,Finset.sum_smul,mul_smul]

include flat in
theorem transport_five [DecidableEq I] (x v i j l r w : I) (ev : S x v) (ew : S x w) :
    moveFive (cell b h g χ) (pentavalent b h p) x v i j l r w =
      if v = w then pentavalent b h p v i j l r else 0 := by
  apply (b.scale w).injective
  rw [b.scale_apply,← read_move b h g χ p x v i j l r w ew,move_flat g _ p flat]
  by_cases e : v = w
  · subst w
    rw [g.dual x v ev,ite_eq_left rfl,pentavalent,LinearEquiv.apply_symm_apply]
    exact congrArg (readFive h v i j l r v) (comp_id (p.app (V v)))
  · rw [b.orthogonal e (g.into x v ≫ g.out x w),ite_eq_right e,map_zero]
    simp [readFive]


end CatLib.Connection
