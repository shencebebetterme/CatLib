/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Direct sums of categories, virtual projectives and the socle filtration -/

@[expose] public section
noncomputable section

namespace CatLib

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

/-- An abelian category is indecomposable (§1.3.7) if every product presentation has a zero
factor. In finite direct sums of abelian categories, products and direct sums agree.
The candidate factors range over categories in the same universes as `C`. -/
def IsIndecomposableAbelianCategory (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∀ (A B : Type u) [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B],
    Nonempty (C ≌ A × B) → (∀ X : A, IsZero X) ∨ (∀ Y : B, IsZero Y)

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- A finite-algebra presentation of a k-linear abelian category (§1.8.5). The algebra
`A` is finite-dimensional over `k`, so its finitely generated left modules are exactly
its finite-dimensional left modules. Restricting scalars to `k` tests linearity of the
equivalence without imposing commutativity on `A`. -/
def HasFiniteAlgebraPresentation (k : Type u) [Field k] (C : Type*) [Category* C]
    [Abelian C] [Linear k C] : Prop :=
  ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
    (E : C ≌ FGModuleCat.{u} A),
    (E.functor ⋙ forget₂ (FGModuleCat A) (ModuleCat A) ⋙
      ModuleCat.restrictScalars (algebraMap k A)).Linear k

/-- The basis of the projective Grothendieck group in §1.8.13 consists of isomorphism
classes of indecomposable projective objects. -/
abbrev IndecomposableProjectiveClass :=
  Skeleton (ObjectProperty.FullSubcategory (fun X : C => Projective X ∧ Indecomposable X))

/-- The group `K₀(C)` of integral virtual sums of indecomposable projectives in a finite
abelian category. Finite support is explicit in the free abelian group on the classes. -/
abbrev ProjectiveGrothendieckGroup := IndecomposableProjectiveClass C →₀ ℤ

/-- Extending coefficients of `K₀(C)` from ℤ to `k` gives the virtual projective objects. -/
abbrev VirtualProjective (k : Type*) [Field k] := ProjectiveGrothendieckGroup C ⊗[ℤ] k

variable {C}

/-- The socle `W` of `X` is the sum (least upper bound) of all simple subobjects.
This universal property makes sense without choosing arbitrary coproducts in `C`. -/
def IsSocle {X : C} (W : Subobject X) : Prop :=
  IsLUB {S : Subobject X | Simple (S : C)} W

/-- Two subobjects satisfying the socle property are equal. -/
theorem IsSocle.unique {X : C} {V W : Subobject X} (hV : IsSocle V) (hW : IsSocle W) :
    V = W := IsLUB.unique hV hW

/-- Formula (1.10). Stage zero is zero. Each next stage is the inverse image of the
socle of the quotient by the preceding stage. -/
inductive IsSocleLayer (X : C) : ℕ → Subobject X → Prop
  /-- The filtration starts at zero. -/
  | zero : IsSocleLayer X 0 ⊥
  /-- For a stage `S`, take the inverse image of the socle `W` of `X/S`. -/
  | succ {n : ℕ} {S : Subobject X} (hS : IsSocleLayer X n S)
      (W : Subobject (cokernel S.arrow)) (hW : IsSocle W) :
      IsSocleLayer X (n + 1) ((Subobject.pullback (cokernel.π S.arrow)).obj W)

/-- Each stage of a socle filtration is independent of the witnesses used to construct it. -/
theorem IsSocleLayer.unique {X : C} {n : ℕ} {S T : Subobject X}
    (hS : IsSocleLayer X n S) (hT : IsSocleLayer X n T) : S = T := by
  induction hS generalizing T with
  | zero => cases hT; rfl
  | succ h W hW ih =>
    cases hT with
    | succ h' V hV =>
      cases ih h'
      rw [hW.unique hV]

/-- Stage `i` of the coradical filtration of the category consists of the objects that
have reached the top in at most `i + 1` socle layers (§1.13.2). -/
def coradicalFiltration (C : Type u) [Category.{v} C] [Abelian C] (i : ℕ) : ObjectProperty C :=
  fun X => ∃ n ≤ i + 1, IsSocleLayer X n ⊤

/-- Increasing the permitted Loewy length preserves membership in the category filtration. -/
theorem coradicalFiltration_mono (C : Type u) [Category.{v} C] [Abelian C] :
    Monotone (coradicalFiltration C) := by
  intro i j hij X
  rintro ⟨n, hn, h⟩
  exact ⟨n, hn.trans (Nat.add_le_add_right hij 1), h⟩

end CatLib
