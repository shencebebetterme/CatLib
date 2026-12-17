/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:15:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteAlgebraColumns
public import CatLib.FusionCategory.Frobenius.Coinvariants
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Split families of free columns are closed under products

In a semisimple category a monomorphism from a sum of copies of `A` splits.
The rows of a splitting are composition-dual to the free columns. We show
directly that such dual rows exist for every iterated product, without
requiring the rows themselves to be module morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FreeColumn
open CategoryTheory MonoidalCategory Limits
open scoped MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A U V W : C} [MonObj A]

/-- The free extension of a single column, with source identified with `A`. -/
def free (u : 𝟙_ C ⟶ U ⊗ A) : A ⟶ U ⊗ A := (λ_ A).inv ≫ extend u

theorem extend_extend (f : W ⟶ V ⊗ A) (g : V ⟶ U ⊗ A) :
    extend (f ≫ extend g) = extend f ≫ extend g := by
  unfold extend
  calc
    _ = f ▷ A ≫ g ▷ A ▷ A ≫ (α_ U A A).hom ▷ A ≫ (α_ U (A ⊗ A) A).hom ≫
        U ◁ (μ[A] ▷ A ≫ μ[A]) := by monoidal
    _ = _ := by
      rw [MonObj.mul_assoc]
      simp only [Category.assoc]
      rw [whisker_exchange_assoc]
      monoidal

/-- The tensor product of free columns can be computed one factor at a time. -/
theorem free_star (v : 𝟙_ C ⟶ V ⊗ A) (u : 𝟙_ C ⟶ U ⊗ A) :
    free (star v u) = free v ≫ V ◁ free u ≫ (α_ V U A).inv := by
  rw [free, star, extend_extend, ← Category.assoc]
  exact congrArg (fun t => free v ≫ t) (by unfold free extend insert; monoidal)

variable [Preadditive C] [MonoidalPreadditive C] {ι κ : Type*}

/-- Composition-dual rows of the free family, expressed independently of
a choice of finite biproduct. -/
def SplitFamily (u : ι → (𝟙_ C ⟶ U ⊗ A)) : Prop :=
  ∃ p : ι → (U ⊗ A ⟶ A), (∀ i, free (u i) ≫ p i = 𝟙 A) ∧
    ∀ i j, i ≠ j → free (u i) ≫ p j = 0

theorem SplitFamily.star {v : ι → (𝟙_ C ⟶ V ⊗ A)} {u : κ → (𝟙_ C ⟶ U ⊗ A)}
    (hv : SplitFamily v) (hu : SplitFamily u) :
    SplitFamily (fun ij : ι × κ => FreeColumn.star (v ij.1) (u ij.2)) := by
  obtain ⟨p, hp, hp'⟩ := hv
  obtain ⟨q, hq, hq'⟩ := hu
  refine ⟨fun ij => (α_ V U A).hom ≫ V ◁ q ij.2 ≫ p ij.1, ?_, ?_⟩
  · rintro ⟨i, j⟩
    simp only [free_star, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      hq, whiskerLeft_id, Category.id_comp, hp]
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [free_star, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    by_cases hj : j = j'
    · subst j'
      have hi : i ≠ i' := fun he => h (by rw [he])
      rw [hq, whiskerLeft_id, Category.id_comp, hp' i i' hi]
    · rw [hq' j j' hj]
      simp

omit [MonoidalPreadditive C] in
theorem splitFamily_iff (u : ι → (𝟙_ C ⟶ U ⊗ A)) [HasBiproduct (fun _ : ι => A)] :
    SplitFamily u ↔ IsSplitMono (biproduct.desc (f := fun _ : ι => A) (fun i => free (u i))) := by
  constructor
  · rintro ⟨p, hp, hp'⟩
    refine ⟨⟨⟨biproduct.lift p, ?_⟩⟩⟩
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc, Category.assoc, biproduct.lift_π]
    by_cases h : i = j
    · subst j
      rw [hp, biproduct.ι_π_self]
    · rw [hp' i j h, biproduct.ι_π_ne _ h]
  · rintro ⟨⟨⟨p, hp⟩⟩⟩
    refine ⟨fun j => p ≫ biproduct.π _ j, ?_, ?_⟩
    · intro i
      rw [← biproduct.ι_desc (f := fun _ : ι => A) (fun j => free (u j)) i,
        Category.assoc, ← Category.assoc _ p, hp, Category.id_comp, biproduct.ι_π_self]
    · intro i j h
      rw [← biproduct.ι_desc (f := fun _ : ι => A) (fun j => free (u j)) i,
        Category.assoc, ← Category.assoc _ p, hp, Category.id_comp, biproduct.ι_π_ne _ h]

/-- Products indexed from the right, as in the braid action on tensor words. -/
def products (u : ι → (𝟙_ C ⟶ U ⊗ A)) :
    (n : ℕ) → (Fin n → ι) → (𝟙_ C ⟶ BraidCoinvariants.word U n ⊗ A)
  | 0, _ => η[A] ≫ (λ_ A).inv
  | n + 1, w => star (products u n (Fin.tail w)) (u (w 0))

theorem SplitFamily.products {u : ι → (𝟙_ C ⟶ U ⊗ A)} (hu : SplitFamily u) (n : ℕ) :
    SplitFamily (FreeColumn.products u n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => (λ_ A).hom, ?_, fun i j h => (h (Subsingleton.elim _ _)).elim⟩
    intro i
    change free (η[A] ≫ (λ_ A).inv) ≫ (λ_ A).hom = 𝟙 A
    unfold free extend
    calc
      _ = (λ_ A).inv ≫ η[A] ▷ A ≫ μ[A] := by monoidal
      _ = _ := by simp
  | succ n ih =>
    obtain ⟨p, hp, hp'⟩ := ih.star hu
    let e (w : Fin (n + 1) → ι) := (Fin.tail w, w 0)
    refine ⟨fun w => p (e w), fun w => hp (e w), ?_⟩
    intro w w' h
    apply hp' (e w) (e w')
    intro he
    apply h
    funext i
    refine Fin.cases (congrArg Prod.snd he) (fun j => ?_) i
    exact congrFun (congrArg Prod.fst he) j

end CatLib.Frobenius.FreeColumn
