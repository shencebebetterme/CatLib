/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:02:50 +08:00
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic

/-! # Subcomplex selected by termwise endomorphisms

Only preservation of the selected images is required. In particular,
a projection onto the subcomplex need not be a chain map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.ImageComplex
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]
    (K : ChainComplex C ℕ) (e : ∀ n, K.X n ⟶ K.X n)
    (h : ∀ n, e (n+1) ≫ K.d (n+1) n ≫ e n = e (n+1) ≫ K.d (n+1) n)

def boundary (n : ℕ) : image (e (n+1)) ⟶ image (e n) :=
  image.ι (e (n+1)) ≫ K.d (n+1) n ≫ factorThruImage (e n)

include h in
theorem boundary_ι (n : ℕ) :
    boundary K e n ≫ image.ι (e n) = image.ι (e (n+1)) ≫ K.d (n+1) n := by
  apply (cancel_epi (factorThruImage (e (n+1)))).mp
  rw [boundary, Category.assoc, Category.assoc, image.fac, image.fac_assoc,
    image.fac_assoc, h]

include h in
theorem boundary_comp (n : ℕ) : boundary K e (n+1) ≫ boundary K e n = 0 := by
  apply (cancel_mono (image.ι (e n))).mp
  rw [Category.assoc, boundary_ι K e h, ← Category.assoc, boundary_ι K e h,
    Category.assoc, K.d_comp_d, comp_zero, zero_comp]

def subcomplex : ChainComplex C ℕ :=
  ChainComplex.of (fun n => image (e n)) (boundary K e) (boundary_comp K e h)

def inclusion : subcomplex K e h ⟶ K where
  f n := image.ι (e n)
  comm' i j hij := by
    have eq : j + 1 = i := hij
    subst i
    simp only [subcomplex, ChainComplex.of, ChainComplex.of_d]
    exact (boundary_ι K e h j).symm

theorem inclusion_fixed (n : ℕ) (he : e n ≫ e n = e n) :
    (inclusion K e h).f n ≫ e n = (inclusion K e h).f n := by
  change image.ι _ ≫ _ = image.ι _
  apply (cancel_epi (factorThruImage (e n))).mp
  rw [image.fac_assoc, image.fac, he]

end CatLib.Frobenius.Hochschild.ImageComplex
