/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:10:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorFamily

/-!
# The radical of a character

Two operator families represent the same vector if every contraction with
a test family has the same scalar value. Substitution and multiplication
descend to these classes. A universal element exhibits their representing
object by `S(X)/rad ≃ (X ⟶ A)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorSystem.Character
open CategoryTheory MonoidalCategory OperatorFamily
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {k : Type*} [Field k] [Linear k C]
    {W : ℕ → C} {S : OperatorSystem k W} (χ : S.Character) {X Y Z A : C}

/-- Equality after pairing with every other family and closing all parameter slots. -/
def Equivalent (a b : OperatorFamily W X) : Prop :=
  ∀ ⦃Y : C⦄ (c : OperatorFamily W Y), c ∈ S.space Y → ∀ t : 𝟙_ C ⟶ X ⊗ Y,
    χ.eval ((a.product c).pre t) = χ.eval ((b.product c).pre t)

/-- A universal family `u` induces a natural bijection from `Hom(X,A)`
to families on `X` modulo the radical. -/
structure IsUniversal (u : OperatorFamily W A) : Prop where
  mem : u ∈ S.space A
  surj : ∀ {X : C} (a : OperatorFamily W X), a ∈ S.space X →
    ∃ f : X ⟶ A, χ.Equivalent a (u.pre f)
  inj : ∀ {X : C} {f g : X ⟶ A}, χ.Equivalent (u.pre f) (u.pre g) → f = g

namespace Equivalent
variable {χ} {a b e : OperatorFamily W X} {c d : OperatorFamily W Y}

@[refl] theorem refl (a : OperatorFamily W X) : χ.Equivalent a a :=
  fun ⦃_⦄ _ _ _ => rfl

@[symm] theorem symm (h : χ.Equivalent a b) : χ.Equivalent b a :=
  fun ⦃_⦄ c hc t => (h c hc t).symm

@[trans] theorem trans (h : χ.Equivalent a b) (j : χ.Equivalent b e) :
    χ.Equivalent a e := fun ⦃_⦄ c hc t => (h c hc t).trans (j c hc t)

theorem pre (h : χ.Equivalent a b) (f : Y ⟶ X) :
    χ.Equivalent (a.pre f) (b.pre f) := by
  intro Z c hc t
  have eq (a : OperatorFamily W X) :
      (a.pre f).product c = (a.product c).pre (f ▷ Z) := by
    simpa using product_natural a c f (𝟙 Z)
  rw [eq, eq, pre_comp, pre_comp]
  exact h c hc _

theorem product_left (h : χ.Equivalent a b) (hc : c ∈ S.space _) :
    χ.Equivalent (a.product c) (b.product c) := by
  intro Z u hu t
  rw [product_assoc, product_assoc, pre_comp, pre_comp]
  exact h _ (S.product hc hu) _

theorem product (h : χ.Equivalent a b) (j : χ.Equivalent c d)
    (hb : b ∈ S.space _) (hc : c ∈ S.space _) (hd : d ∈ S.space _) :
    χ.Equivalent (a.product c) (b.product d) := by
  refine (h.product_left hc).trans ?_
  rw [S.comm hb hc, S.comm hb hd]
  exact (j.product_left hb).pre _

variable [MonoidalPreadditive C]

theorem add {a' b' : OperatorFamily W X} (h : χ.Equivalent a b) (j : χ.Equivalent a' b') :
    χ.Equivalent (a + a') (b + b') := by
  intro Y c hc t
  rw [add_product, add_product, add_pre, add_pre, map_add, map_add, h c hc t, j c hc t]

theorem smul [MonoidalLinear k C] (h : χ.Equivalent a b) (r : k) :
    χ.Equivalent (r • a) (r • b) := by
  intro Y c hc t
  rw [smul_product, smul_product, smul_pre, smul_pre, map_smul, map_smul, h c hc t]

theorem sum {I : Type*} (s : Finset I) {a b : I → OperatorFamily W X}
    (h : ∀ i ∈ s, χ.Equivalent (a i) (b i)) :
    χ.Equivalent (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end Equivalent
end CatLib.OperatorSystem.Character
