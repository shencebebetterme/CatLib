/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:55:59 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FramedCategory

/-! # Finite biproducts of framed objects -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple.Framed
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] {K : IntermediateField ℚ k}
    {C : Type*} [Category* C] [Abelian C] [Linear k C]
    {n : ℕ} (A : Fin n → Framed K C)

abbrev family := fun i => (A i).obj

/-- Concatenation of simple frames. -/
def sumFrame : AlgebraicFrame k (⨁ family A) where
  index := (i : Fin n) × (A i).frame.index
  label t := (A t.1).frame.label t.2
  ι t := (A t.1).frame.ι t.2 ≫ biproduct.ι (family A) t.1
  π t := biproduct.π (family A) t.1 ≫ (A t.1).frame.π t.2
  total := by
    simp only [Fintype.sum_sigma, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (AlgebraicFrame.π _ _) (AlgebraicFrame.ι _ _)]
    simp only [← Preadditive.sum_comp, AlgebraicFrame.total, Category.id_comp, biproduct.total]
  pairing := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    dsimp
    rw [Category.assoc, ← Category.assoc (biproduct.ι _ _)]
    by_cases h : i = j
    · subst j
      rw [biproduct.ι_π_self, Category.id_comp]
      exact (A i).frame.pairing a b
    · rw [biproduct.ι_π_ne _ h]
      exact Or.inl (by simp)

def sumObj : Framed K C where
  obj := ⨁ family A
  frame := sumFrame A
  rational := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    dsimp only [sumFrame]
    rw [Category.id_comp, Category.assoc, ← Category.assoc (biproduct.ι _ _)]
    by_cases h : i = j
    · subst j
      rw [biproduct.ι_π_self, Category.id_comp]
      exact (A i).rational.pairing a b
    · rw [biproduct.ι_π_ne _ h]
      exact Or.inl (by simp)

def sumInclusion (i : Fin n) : A i ⟶ sumObj A :=
  ⟨biproduct.ι (family A) i, by
    rintro a ⟨j,b⟩
    dsimp only [sumObj, sumFrame]
    rw [← Category.assoc (biproduct.ι _ _)]
    by_cases h : i = j
    · subst j
      rw [biproduct.ι_π_self, Category.id_comp]
      exact (A i).rational.pairing a b
    · rw [biproduct.ι_π_ne _ h]
      exact Or.inl (by simp)⟩

def sumProjection (j : Fin n) : sumObj A ⟶ A j :=
  ⟨biproduct.π (family A) j, by
    rintro ⟨i,a⟩ b
    dsimp only [sumObj, sumFrame]
    rw [Category.assoc, ← Category.assoc (biproduct.ι _ _)]
    by_cases h : i = j
    · subst j
      rw [biproduct.ι_π_self, Category.id_comp]
      exact (A i).rational.pairing a b
    · rw [biproduct.ι_π_ne _ h]
      exact Or.inl (by simp)⟩

def sumBicone : Bicone A where
  pt := sumObj A
  π := sumProjection A
  ι := sumInclusion A
  ι_π := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [dite_eq_left rfl]
      exact Subtype.ext (biproduct.ι_π_self (family A) i)
    · rw [dite_eq_right h]
      exact Subtype.ext (biproduct.ι_π_ne (family A) h)

instance finiteBiproducts : HasFiniteBiproducts (Framed K C) where
  out n := ⟨fun A => hasBiproduct_of_total (sumBicone A) (by
    apply (forget K C).map_injective
    rw [Functor.map_sum]
    exact biproduct.total (f := family A))⟩

end CatLib.Semisimple.Framed
