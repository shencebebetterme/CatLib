/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Product
public import CatLib.TwoCategory.Classification.BaseChange.Multifusion
public import CatLib.TwoCategory.Classification.Gray.Families
public import CatLib.TwoCategory.Classification.Gray.Unions

@[expose] public section
/-!
# Products and disjoint unions of finite semisimple 2-categories

## Main results

* `CatLib.HigherCategory.GrayCategories.isFiniteSemisimple_families`: the categories of 1-morphisms of a
  product.
* `CatLib.HigherCategory.GrayCategories.isFiniteSemisimple_union`: those of a disjoint union.
-/

universe w u

open CategoryTheory CatLib.TwoCategory Limits ZeroObject

namespace CatLib.HigherCategory.GrayCategories

variable {k : Type w} [Field k]

open scoped PiAbelian

section

variable {ι : Type} [Finite ι] {B : ι → LinearTwoCat.{w, u} k}

/-- The categories of 1-morphisms of a product of linear 2-categories are finite semisimple if those
of the factors are. -/
theorem isFiniteSemisimple_families (h : ∀ i (x y : B i), Linear.IsFiniteSemisimple k (x ⟶ y))
    (X Y : families B) : Linear.IsFiniteSemisimple k (X ⟶ Y) :=
  (fun (P Q : ∀ i, B i) =>
    Linear.IsFiniteSemisimple.pi (C := fun i => P i ⟶ Q i)
      (fun i => h i (P i) (Q i))) X Y

end

/-- The categories of 1-morphisms of a disjoint union of linear 2-categories are finite semisimple
if those of its members are. -/
theorem isFiniteSemisimple_union {J : Type} {B : J → LinearTwoCat.{w, u} k}
    (h : ∀ j (x y : B j), Linear.IsFiniteSemisimple k (x ⟶ y)) :
    ∀ a b : union B, Linear.IsFiniteSemisimple k (a ⟶ b) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij
    have := (h i x y).1
    let F := inclusion B i x y
    have : F.Full := ⟨fun θ => ⟨θ, rfl⟩⟩
    have : F.Faithful := ⟨fun h => h⟩
    have : F.EssSurj := ⟨fun G => by
      cases G with
      | zero => exact ⟨0, ⟨{
          hom := PUnit.unit
          inv := PUnit.unit
          hom_inv_id := ((isZero_zero _).eq_of_src _ _ : (0 : (0 : x ⟶ y) ⟶ 0) = 𝟙 0)
          inv_hom_id := rfl }⟩⟩
      | of g => exact ⟨g, ⟨Iso.refl _⟩⟩⟩
    have : F.IsEquivalence := { }
    have : F.Additive := { }
    have : F.Linear k := { }
    exact MultifusionClassification.isFiniteSemisimple_of_isEquivalence
      (B := inObj B i x ⟶ inObj B i y) F (h i x y)
  · have hz (G : inObj B i x ⟶ inObj B j y) : G = zeroHom _ _ := by
      cases G with
      | zero => rfl
      | of => exact (hij rfl).elim
    have hs (G G' : inObj B i x ⟶ inObj B j y) : Subsingleton (G ⟶ G') := by
      rw [hz G]
      exact inferInstanceAs (Subsingleton PUnit)
    let X : ∀ e : Empty, (e.elim : LinearTwoCat.{w, u} k) := fun e => e.elim
    let F : (∀ e : Empty, (X e ⟶ X e)) ⥤ (inObj B i x ⟶ inObj B j y) :=
      (Functor.const _).obj (zeroHom _ _)
    have : F.Full := ⟨fun θ => ⟨fun e => e.elim, (hs _ _).elim _ _⟩⟩
    have : F.Faithful := ⟨fun _ => funext fun e => e.elim⟩
    have : F.EssSurj := ⟨fun G => ⟨fun e => e.elim, ⟨eqToIso (hz G).symm⟩⟩⟩
    have : F.IsEquivalence := { }
    have : F.Additive := ⟨(hs _ _).elim _ _⟩
    have : F.Linear k := ⟨fun _ _ => (hs _ _).elim _ _⟩
    exact MultifusionClassification.isFiniteSemisimple_of_isEquivalence
      (B := inObj B i x ⟶ inObj B j y) F (Linear.IsFiniteSemisimple.pi (C := fun e => X e ⟶ X e) (fun e => e.elim))

end CatLib.HigherCategory.GrayCategories
