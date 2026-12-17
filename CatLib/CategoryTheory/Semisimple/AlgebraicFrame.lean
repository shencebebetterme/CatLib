/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:27:13 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Simple decompositions and algebraic matrices

In a split semisimple category a finite family of inclusions and projections
resolving the identity supplies matrix coordinates. We allow redundancy but
require the coefficients of the identity itself to be algebraic. This choice
is stable under tensor products and under applying an additive functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [CharZero k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

/-- An algebraic scalar between simple representatives. -/
def AlgScalar {i j : SimpleClass C} (f : i.rep ⟶ j.rep) : Prop :=
  f = 0 ∨ ∃ (e : i = j) (a : k), a ∈ algebraicClosure ℚ k ∧
    f = a • eqToHom (congrArg SimpleClass.rep e)

/-- A finite decomposition through the fixed simple representatives, with
algebraic pairings between the inclusions and projections. -/
structure AlgebraicFrame (X : C) where
  index : Type
  [finite : Fintype index]
  label : index → SimpleClass C
  ι : ∀ i, (label i).rep ⟶ X
  π : ∀ i, X ⟶ (label i).rep
  total : ∑ i, π i ≫ ι i = 𝟙 X
  pairing : ∀ i j, AlgScalar k (ι i ≫ π j)

attribute [instance] AlgebraicFrame.finite

variable {k} {i j l : SimpleClass C} {f : i.rep ⟶ j.rep}

namespace AlgScalar

theorem zero (i j : SimpleClass C) : AlgScalar k (0 : i.rep ⟶ j.rep) := Or.inl rfl

theorem id (i : SimpleClass C) : AlgScalar k (𝟙 i.rep) :=
  Or.inr ⟨rfl, 1, one_mem _, by simp⟩

theorem smul (h : AlgScalar k f) {a : k} (ha : a ∈ algebraicClosure ℚ k) :
    AlgScalar k (a • f) := by
  rcases h with rfl | ⟨e,b,hb,rfl⟩
  · exact Or.inl (smul_zero _)
  · exact Or.inr ⟨e,a*b,mul_mem ha hb,(mul_smul _ _ _).symm⟩

theorem add (h : AlgScalar k f) {g : i.rep ⟶ j.rep} (u : AlgScalar k g) :
    AlgScalar k (f+g) := by
  rcases h with rfl | ⟨e,a,ha,rfl⟩
  · rwa [zero_add]
  rcases u with rfl | ⟨_,b,hb,rfl⟩
  · rw [add_zero]
    exact Or.inr ⟨e,a,ha,rfl⟩
  · exact Or.inr ⟨e,a+b,add_mem ha hb,(add_smul _ _ _).symm⟩

theorem sum {I : Type*} [Fintype I] (v : I → (i.rep ⟶ j.rep))
    (h : ∀ a, AlgScalar k (v a)) : AlgScalar k (∑ a, v a) := by
  exact Finset.sum_induction _ _ (fun _ _ x y => x.add y) (zero i j) (fun a _ => h a)

theorem comp (h : AlgScalar k f) {g : j.rep ⟶ l.rep} (u : AlgScalar k g) :
    AlgScalar k (f ≫ g) := by
  rcases h with rfl | ⟨rfl,a,ha,rfl⟩
  · exact Or.inl zero_comp
  · simpa using u.smul ha

end AlgScalar

namespace AlgebraicFrame
variable {X Y Z : C}

/-- The singleton frame on a simple representative. -/
def simple (k : Type*) [Field k] [CharZero k] [Linear k C] (i : SimpleClass C) :
    AlgebraicFrame k i.rep where
  index := Unit
  label _ := i
  ι _ := 𝟙 _
  π _ := 𝟙 _
  total := by simp
  pairing _ _ := by simpa using AlgScalar.id (k := k) i

/-- Semisimplicity supplies a frame with Kronecker pairings. -/
theorem nonempty (h : IsFiniteSemisimple X) : Nonempty (AlgebraicFrame k X) := by
  obtain ⟨n,v,⟨e⟩⟩ := h.exists_rep_decomposition
  let V (i : Fin n) := (v i).rep
  refine ⟨⟨Fin n, v, (fun i => biproduct.ι V i ≫ e.inv),
    (fun i => e.hom ≫ biproduct.π V i), ?_, ?_⟩⟩
  · simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]
  · intro i j
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    by_cases hij : i = j
    · subst j
      rw [biproduct.ι_π_self]
      exact AlgScalar.id _
    · exact Or.inl (biproduct.ι_π_ne V hij)

/-- Algebraic entries in the two frames. -/
def Defined (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) (f : X ⟶ Y) : Prop :=
  ∀ i j, AlgScalar k (A.ι i ≫ f ≫ B.π j)

variable {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y} {D : AlgebraicFrame k Z}
    {u : X ⟶ Y} {v : Y ⟶ Z}

theorem defined_id (A : AlgebraicFrame k X) : A.Defined A (𝟙 X) := by
  intro i j
  rw [Category.id_comp]
  exact A.pairing i j

theorem defined_zero (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) :
    A.Defined B 0 := fun _ _ => Or.inl (by simp)

theorem Defined.comp (hu : A.Defined B u) (hv : B.Defined D v) :
    A.Defined D (u ≫ v) := by
  intro i j
  have h := AlgScalar.sum _ fun r => (hu i r).comp (hv r j)
  simp only [Category.assoc, ← Preadditive.comp_sum] at h
  simp_rw [← Category.assoc (B.π _) (B.ι _)] at h
  rw [← Preadditive.sum_comp, B.total, Category.id_comp] at h
  rwa [Category.assoc u]

theorem Defined.smul (hu : A.Defined B u) {a : k} (ha : a ∈ algebraicClosure ℚ k) :
    A.Defined B (a • u) := fun i j => by simpa using (hu i j).smul ha

theorem defined_sum {I : Type*} [Fintype I] {w : I → (X ⟶ Y)}
    (hw : ∀ i, A.Defined B (w i)) : A.Defined B (∑ i, w i) := by
  intro i j
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact AlgScalar.sum _ fun r => hw r i j

/-- Every arrow is recovered from the simple matrix entries. -/
theorem expand (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) (u : X ⟶ Y) :
    ∑ i, ∑ j, A.π i ≫ (A.ι i ≫ u ≫ B.π j) ≫ B.ι j = u := by
  simp only [Category.assoc, ← Preadditive.comp_sum, B.total, Category.comp_id]
  simp_rw [← Category.assoc (A.π _) (A.ι _)]
  rw [← Preadditive.sum_comp, A.total, Category.id_comp]

end AlgebraicFrame
end CatLib.Semisimple
