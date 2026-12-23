/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:31:18 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalScalarExtension
public import CatLib.AlgebraicGeometry.CommonPoint

/-! # Specialization on finitely many morphisms in a scalar extension

Given a point of a coefficient subalgebra, specialize finite linear
combinations whose coefficients lie in it. A linear extension of the point
proves uniqueness. Multiplicativity is used only on the subalgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory LinearTensorProduct Filter
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K L C : Type*} [Field K] [Field L] [Algebra K L]
  [Category* C] [Preadditive C] [Linear K C] {X Y Z U : C}
local notation "J" => of K L C

variable {A : Subalgebra K L} {φ : A →ₐ[K] K}

inductive Specializes (φ : A →ₐ[K] K) :
    ((J).obj X ⟶ (J).obj Y) → (X ⟶ Y) → Prop
  | term (a : A) (f : X ⟶ Y) : Specializes φ ((a.val : L) ⊗ₜ[K] f) (φ a • f)
  | add {f g u v} : Specializes φ f u → Specializes φ g v → Specializes φ (f+g) (u+v)

namespace Specializes

variable {f : (of K L C).obj X ⟶ (of K L C).obj Y} {u v : X ⟶ Y}

theorem eval (h : Specializes φ f u) (e : L →ₗ[K] K)
    (he : e.comp A.toSubmodule.subtype = φ.toLinearMap) :
    TensorProduct.lid K (X ⟶ Y) (e.rTensor (X ⟶ Y) f) = u := by
  induction h with
  | term a g =>
    have t : e a.val = φ a := DFunLike.congr_fun he a
    change TensorProduct.lid K (X ⟶ Y) (e a.val ⊗ₜ[K] g) = _
    rw [TensorProduct.lid_tmul,t]
  | add _ _ h i => rw [map_add,map_add,h,i]

theorem unique (h : Specializes φ f u) (g : Specializes φ f v) : u = v := by
  obtain ⟨e,he⟩ := LinearMap.exists_extend (p:=A.toSubmodule) φ.toLinearMap
  exact (h.eval e he).symm.trans (g.eval e he)

theorem constant (φ : A →ₐ[K] K) (u : X ⟶ Y) : Specializes φ ((J).map u) u := by
  have h := Specializes.term (C:=C) (φ:=φ) 1 u
  rw [map_one,one_smul] at h
  exact h

theorem comp {g : (J).obj Y ⟶ (J).obj Z} {w : Y ⟶ Z}
    (h : Specializes φ f u) (t : Specializes φ g w) :
    Specializes φ (f ≫ g) (u ≫ w) := by
  induction h with
  | add _ _ a b => rw [Preadditive.add_comp,Preadditive.add_comp]; exact a.add b
  | term a p =>
    induction t with
    | add _ _ c d => rw [Preadditive.comp_add,Preadditive.comp_add]; exact c.add d
    | term b q =>
      rw [Linear.comp_smul,Linear.smul_comp,smul_smul,← map_mul]
      exact Specializes.term (φ:=φ) (b*a) (p ≫ q)

/-- All sufficiently large finite sets of coefficients admit specialization
of a given morphism at every point. -/
theorem eventually (f : (J).obj X ⟶ (J).obj Y) :
    ∀ᶠ s : Finset L in atTop, ∀ φ : (Algebra.adjoin K (s : Set L)) →ₐ[K] K,
      ∃ u : X ⟶ Y, Specializes φ f u := by
  induction f using hom_induction with
  | tmul a b =>
    filter_upwards [eventually_ge_atTop ({a} : Finset L)] with s hs φ
    exact ⟨_,Specializes.term (φ:=φ) ⟨a,Algebra.subset_adjoin (hs (Finset.mem_singleton_self _))⟩ b⟩
  | add _ _ h i =>
    filter_upwards [h,i] with s a b φ
    obtain ⟨_,t⟩ := a φ
    obtain ⟨_,w⟩ := b φ
    exact ⟨_,t.add w⟩

theorem point [IsAlgClosed K] (s : Finset L) :
    Nonempty ((Algebra.adjoin K (s : Set L)) →ₐ[K] K) := by
  let : Algebra.FiniteType K (Algebra.adjoin K (s : Set L)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  exact Affine.exists_point K _

end Specializes
end CatLib.ScalarExtension
