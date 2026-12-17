/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:33:42 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Formal power series in the hom groups of a category

The extension `D⟦t⟧` of a preadditive category has the same objects and
formal series of morphisms. Composition and tensor product use Cauchy sums.
This lets us write all orders of a deformation in a single coherence diagram.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalPreadditive Finset
set_option backward.isDefEq.respectTransparency false

/-- A copy of the objects of `D` with power series as morphisms. -/
structure FormalSeries (D : Type*) where
  obj : D

namespace FormalSeries

/-- Reassociate the finite sum over `i + j + k = n`. -/
theorem sum_antidiagonal_assoc {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → ℕ → A) :
    (∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, f q.1 q.2 p.2) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨(p.2.1, p.2.2 + p.1.2), p.2.2, p.1.2⟩)
    (fun p _ => ⟨(p.1.1 + p.2.1, p.2.2), p.1.1, p.2.1⟩) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals
    rintro ⟨⟨i, j⟩, k, l⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp [h.2, h.1, add_assoc]
  omega

variable {D : Type*} [Category* D] [Preadditive D]

/-- Constant series embedded at degree zero. -/
def const {X Y : D} (f : X ⟶ Y) (n : ℕ) : X ⟶ Y := if n = 0 then f else 0

/-- Cauchy composition, with finite sums in each hom group. -/
def convolution {X Y Z : D} (f : ℕ → (X ⟶ Y)) (g : ℕ → (Y ⟶ Z)) (n : ℕ) : X ⟶ Z :=
  ∑ p ∈ antidiagonal n, f p.1 ≫ g p.2

@[simp] theorem const_convolution {X Y Z : D} (f : X ⟶ Y) (g : ℕ → (Y ⟶ Z)) (n : ℕ) :
    convolution (const f) g n = f ≫ g n := by
  unfold convolution
  rw [sum_eq_single_of_mem (0,n) (by simp)]
  · simp [const]
  · intro p hp h
    have hn : p.1 ≠ 0 := by
      rw [mem_antidiagonal] at hp
      exact fun hu => h (Prod.ext hu (by omega))
    simp [const, hn]

@[simp] theorem convolution_const {X Y Z : D} (f : ℕ → (X ⟶ Y)) (g : Y ⟶ Z) (n : ℕ) :
    convolution f (const g) n = f n ≫ g := by
  unfold convolution
  rw [sum_eq_single_of_mem (n,0) (by simp)]
  · simp [const]
  · intro p hp h
    have hn : p.2 ≠ 0 := by
      rw [mem_antidiagonal] at hp
      exact fun hu => h (Prod.ext (by omega) hu)
    simp [const, hn]

instance : Category (FormalSeries D) where
  Hom X Y := ℕ → (X.obj ⟶ Y.obj)
  id X := const (𝟙 X.obj)
  comp := convolution
  id_comp := by intros; funext n; simp
  comp_id := by intros; funext n; simp
  assoc := by
    intro W X Y Z f g h
    funext n
    simp only [convolution, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    exact sum_antidiagonal_assoc n (fun i j l => f i ≫ g j ≫ h l)

variable {W X Y Z : FormalSeries D}

/-- Extract the coefficient of `tⁿ`. -/
abbrev coeff (f : X ⟶ Y) (n : ℕ) : X.obj ⟶ Y.obj := f n

/-- Assemble a morphism from its coefficients. -/
abbrev ofCoeffs (f : ℕ → (X.obj ⟶ Y.obj)) : X ⟶ Y := f

@[ext] theorem ext_hom {f g : X ⟶ Y} (h : ∀ n, coeff f n = coeff g n) : f = g := funext h

theorem coeff_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    coeff (f ≫ g) n = ∑ p ∈ antidiagonal n, coeff f p.1 ≫ coeff g p.2 := rfl

@[simp] theorem coeff_comp_zero (f : X ⟶ Y) (g : Y ⟶ Z) :
    coeff (f ≫ g) 0 = coeff f 0 ≫ coeff g 0 := by simp [coeff_comp]

@[simp] theorem coeff_id (X : FormalSeries D) (n : ℕ) :
    coeff (𝟙 X) n = const (𝟙 X.obj) n := rfl

/-- The constant morphism with value `f`. -/
abbrev constant (f : X.obj ⟶ Y.obj) : X ⟶ Y := const f

@[simp] theorem coeff_constant (f : X.obj ⟶ Y.obj) (n : ℕ) :
    coeff (constant (X := X) (Y := Y) f) n = const f n := rfl

@[simp] theorem coeff_constant_comp (f : X.obj ⟶ Y.obj) (g : Y ⟶ Z) (n : ℕ) :
    coeff (constant (X := X) f ≫ g) n = f ≫ coeff g n := const_convolution f g n

@[simp] theorem coeff_comp_constant (f : X ⟶ Y) (g : Y.obj ⟶ Z.obj) (n : ℕ) :
    coeff (f ≫ constant (Y := Z) g) n = coeff f n ≫ g := convolution_const f g n

@[simp] theorem constant_comp_constant (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    constant (X := X) (Y := Y) f ≫ constant (Y := Z) g = constant (f ≫ g) := by
  ext n
  rw [coeff_constant_comp, coeff_constant, coeff_constant]
  by_cases hn : n = 0 <;> simp [const, hn]

instance : Preadditive (FormalSeries D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ℕ → (X.obj ⟶ Y.obj)))
  add_comp := by
    intro P Q R f f' g
    ext n
    change convolution (fun i => coeff f i + coeff f' i) g n =
      convolution f g n + convolution f' g n
    simp only [convolution, coeff, Preadditive.add_comp, sum_add_distrib]
  comp_add := by
    intro P Q R f g g'
    ext n
    change convolution f (fun i => coeff g i + coeff g' i) n =
      convolution f g n + convolution f g' n
    simp only [convolution, coeff, Preadditive.comp_add, sum_add_distrib]

@[simp] theorem coeff_zero (n : ℕ) : coeff (0 : X ⟶ Y) n = 0 := rfl
@[simp] theorem coeff_add (f g : X ⟶ Y) (n : ℕ) :
    coeff (f + g) n = coeff f n + coeff g n := rfl
@[simp] theorem coeff_sub (f g : X ⟶ Y) (n : ℕ) :
    coeff (f - g) n = coeff f n - coeff g n := rfl

/-- Regard `D` as the constant subcategory of `D⟦t⟧`. -/
def inclusion (D : Type*) [Category* D] [Preadditive D] : D ⥤ FormalSeries D where
  obj X := ⟨X⟩
  map f := constant f
  map_comp := by intros; exact (constant_comp_constant _ _).symm

/-- Coefficient of degree zero, i.e. specialization at `t = 0`. -/
def reduction (D : Type*) [Category* D] [Preadditive D] : FormalSeries D ⥤ D where
  obj X := X.obj
  map f := coeff f 0
  map_comp := by intros; exact coeff_comp_zero _ _


instance (k : Type*) [Semiring k] [Linear k D] : Linear k (FormalSeries D) where
  homModule X Y := inferInstanceAs (Module k (ℕ → (X.obj ⟶ Y.obj)))
  smul_comp _ _ _ r f g := by
    ext n
    change convolution (fun i => r • coeff f i) g n = r • convolution f g n
    simp [convolution, coeff, Finset.smul_sum]
  comp_smul _ _ _ f r g := by
    ext n
    change convolution f (fun i => r • coeff g i) n = r • convolution f g n
    simp [convolution, coeff, Finset.smul_sum]

@[simp] theorem coeff_smul {k : Type*} [Semiring k] [Linear k D] (r : k) (f : X ⟶ Y) (n : ℕ) :
    coeff (r • f) n = r • coeff f n := rfl

@[simp] theorem inclusion_map {U V : D} (f : U ⟶ V) :
    (inclusion D).map f = constant f := rfl

@[simp] theorem inclusion_obj (U : D) : ((inclusion D).obj U).obj = U := rfl

instance : (inclusion D).Additive where
  map_add := by
    intros
    ext n
    by_cases h : n = 0 <;> simp [const, h]

instance : (reduction D).Additive where
  map_add := by intros; rfl

instance (k : Type*) [Semiring k] [Linear k D] : (inclusion D).Linear k where
  map_smul := by
    intros
    ext n
    by_cases h : n = 0 <;> simp [const, h]

instance (k : Type*) [Semiring k] [Linear k D] : (reduction D).Linear k where
  map_smul := by intros; rfl

variable [MonoidalCategory D]

instance : MonoidalCategoryStruct (FormalSeries D) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft X _ _ f n := X.obj ◁ coeff f n
  whiskerRight f Y n := coeff f n ▷ Y.obj
  tensorUnit := ⟨𝟙_ D⟩
  associator X Y Z := (inclusion D).mapIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := (inclusion D).mapIso (λ_ X.obj)
  rightUnitor X := (inclusion D).mapIso (ρ_ X.obj)

@[simp] theorem obj_tensor (X Y : FormalSeries D) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl
@[simp] theorem obj_unit : (𝟙_ (FormalSeries D)).obj = 𝟙_ D := rfl

@[simp] theorem coeff_whiskerLeft (X : FormalSeries D) (f : Y ⟶ Z) (n : ℕ) :
    coeff (X ◁ f) n = X.obj ◁ coeff f n := rfl
@[simp] theorem coeff_whiskerRight (f : X ⟶ Y) (Z : FormalSeries D) (n : ℕ) :
    coeff (f ▷ Z) n = coeff f n ▷ Z.obj := rfl

theorem tensor_def (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ g = f ▷ Y ≫ X ◁ g := rfl

theorem coeff_tensor (f : W ⟶ X) (g : Y ⟶ Z) (n : ℕ) :
    coeff (f ⊗ₘ g) n = ∑ p ∈ antidiagonal n, coeff f p.1 ⊗ₘ coeff g p.2 := by
  rw [tensor_def, coeff_comp]
  simp only [coeff_whiskerLeft, coeff_whiskerRight, tensorHom_def]

@[simp] theorem coeff_tensor_zero (f : W ⟶ X) (g : Y ⟶ Z) :
    coeff (f ⊗ₘ g) 0 = coeff f 0 ⊗ₘ coeff g 0 := by simp [coeff_tensor]

@[simp] theorem associator_hom (X Y Z : FormalSeries D) :
    (α_ X Y Z).hom = constant (α_ X.obj Y.obj Z.obj).hom := rfl

@[simp] theorem leftUnitor_hom (X : FormalSeries D) :
    (λ_ X).hom = constant (λ_ X.obj).hom := rfl

@[simp] theorem rightUnitor_hom (X : FormalSeries D) :
    (ρ_ X).hom = constant (ρ_ X.obj).hom := rfl

variable [MonoidalPreadditive D]

@[simp] theorem whiskerLeft_constant (X : FormalSeries D) (f : Y.obj ⟶ Z.obj) :
    X ◁ constant (X := Y) (Y := Z) f = constant (X.obj ◁ f) := by
  ext n
  by_cases hn : n = 0 <;> simp [const, hn]

@[simp] theorem constant_whiskerRight (f : X.obj ⟶ Y.obj) (Z : FormalSeries D) :
    constant (X := X) (Y := Y) f ▷ Z = constant (f ▷ Z.obj) := by
  ext n
  by_cases hn : n = 0 <;> simp [const, hn]

private theorem wcomp (W : FormalSeries D) (f : X ⟶ Y) (g : Y ⟶ Z) :
    W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g := by
  ext n
  simp only [coeff_comp, coeff_whiskerLeft, whiskerLeft_sum, whiskerLeft_comp]

private theorem compw (f : W ⟶ X) (g : X ⟶ Y) (Z : FormalSeries D) :
    (f ≫ g) ▷ Z = f ▷ Z ≫ g ▷ Z := by
  ext n
  simp only [coeff_comp, coeff_whiskerRight, sum_whiskerRight, comp_whiskerRight]

omit [MonoidalPreadditive D] in
@[reassoc] private theorem exchange (f : W ⟶ X) (g : Y ⟶ Z) :
    W ◁ g ≫ f ▷ Z = f ▷ Y ≫ X ◁ g := by
  ext n
  rw [coeff_comp, coeff_comp, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [coeff_whiskerLeft, coeff_whiskerRight, Prod.fst_swap, Prod.snd_swap,
    whisker_exchange]

instance : MonoidalCategory (FormalSeries D) where
  tensorHom_def := tensor_def
  id_tensorHom_id := by
    intro X Y
    change constant (X := X) (Y := X) (𝟙 _) ▷ Y ≫ X ◁ constant (X := Y) (Y := Y) (𝟙 _) = _
    erw [constant_whiskerRight, whiskerLeft_constant, constant_comp_constant, id_whiskerRight,
      whiskerLeft_id, Category.id_comp]
    rfl
  tensorHom_comp_tensorHom := by
    intros
    simp only [tensor_def, compw, wcomp, Category.assoc, exchange_assoc]
  whiskerLeft_id := by
    intro X Y
    change X ◁ constant (X := Y) (Y := Y) (𝟙 _) = _
    rw [whiskerLeft_constant, whiskerLeft_id]
    rfl
  id_whiskerRight := by
    intro X Y
    change constant (X := X) (Y := X) (𝟙 _) ▷ Y = _
    rw [constant_whiskerRight, id_whiskerRight]
    rfl
  associator_naturality := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f g h
    ext n
    simp only [associator_hom, coeff_comp_constant, coeff_constant_comp, coeff_tensor,
      sum_tensor, tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum, associator_naturality]
    exact sum_antidiagonal_assoc n (fun i j l =>
      (α_ X₁.obj X₂.obj X₃.obj).hom ≫ (coeff f i ⊗ₘ (coeff g j ⊗ₘ coeff h l)))
  leftUnitor_naturality := by intros; ext n; simp
  rightUnitor_naturality := by intros; ext n; simp
  pentagon := by intros; simp
  triangle := by intros; simp

instance : MonoidalPreadditive (FormalSeries D) where
  whiskerLeft_zero := by intros; ext n; simp
  zero_whiskerRight := by intros; ext n; simp
  whiskerLeft_add := by intros; ext n; simp
  add_whiskerRight := by intros; ext n; simp

instance (k : Type*) [Semiring k] [Linear k D] [MonoidalLinear k D] :
    MonoidalLinear k (FormalSeries D) where
  whiskerLeft_smul := by intros; ext n; simp
  smul_whiskerRight := by intros; ext n; simp

/-- Constant series define a strong monoidal functor with identity comparisons. -/
instance : (inclusion D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (F := inclusion D)
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; simp
      μIso_hom_natural_right := by intros; simp
      associativity := by intros; simp
      left_unitality := by intros; simp
      right_unitality := by intros; simp }

@[simp] theorem inclusion_μ (U V : D) :
    Functor.LaxMonoidal.μ (inclusion D) U V = 𝟙 ((inclusion D).obj (U ⊗ V)) := rfl

/-- Specializing at `t = 0` preserves the monoidal structure. -/
instance : (reduction D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (F := reduction D)
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; simp [reduction]
      μIso_hom_natural_right := by intros; simp [reduction]
      associativity := by intros; simp [reduction, const]
      left_unitality := by intros; simp [reduction, const]
      right_unitality := by intros; simp [reduction, const] }

end FormalSeries
end CatLib
