/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:40:18 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.SimpleResolution

/-! # Positive square roots of morphisms in C*-categories -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

def Positive (p : X ⟶ X) := ∃ a : X ⟶ X, p = a ≫ dagger a

theorem positive_square (f : X ⟶ Y) : Positive (f ≫ dagger f) :=
  comp_dagger_positive f

variable {p q : X ⟶ X}

theorem Positive.adjoint (h : Positive p) : dagger p = p := by
  obtain ⟨a,rfl⟩ := h
  simp

theorem Positive.sandwich (h : Positive q) (f : Y ⟶ X) :
    Positive (f ≫ q ≫ dagger f) := by
  obtain ⟨a,rfl⟩ := h
  simpa using positive_square (f ≫ a)

theorem Positive.mul (h : Positive p) (k : Positive q) (e : p ≫ q = q ≫ p) :
    Positive (p ≫ q) := by
  let := endAlgebra X
  let := CStarAlgebra.spectralOrder (End X)
  let := CStarAlgebra.spectralOrderedRing (End X)
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  obtain ⟨c,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Commute.mul_nonneg (star_mul_self_nonneg (End.of b)) (star_mul_self_nonneg (End.of a))
      (show Commute _ _ from End.ext e))
  exact ⟨c.asHom,congrArg End.asHom hc⟩

theorem Positive.zero (h : Positive p) (k : Positive q) (e : p + q = 0) : p = 0 ∧ q = 0 := by
  let := endAlgebra X
  let := CStarAlgebra.spectralOrder (End X)
  let := CStarAlgebra.spectralOrderedRing (End X)
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  have t : star (End.of a) * End.of a + star (End.of b) * End.of b = 0 := End.ext e
  have z := (add_eq_zero_iff_of_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)).mp t
  exact ⟨congrArg End.asHom z.1,congrArg End.asHom z.2⟩

theorem Positive.has_root (h : Positive p) : ∃ r : X ⟶ X, Positive r ∧ r ≫ r = p := by
  let := endAlgebra X
  let := CStarAlgebra.spectralOrder (End X)
  let := CStarAlgebra.spectralOrderedRing (End X)
  obtain ⟨a,rfl⟩ := h
  let z := star (End.of a) * End.of a
  obtain ⟨u,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.sqrt_nonneg z)
  exact ⟨(CFC.sqrt z).asHom,⟨u.asHom,congrArg End.asHom h⟩,
    congrArg End.asHom (CFC.sqrt_mul_sqrt_self z (star_mul_self_nonneg _))⟩

def root (h : Positive p) := h.has_root.choose

theorem root_positive (h : Positive p) : Positive (root h) := h.has_root.choose_spec.1

@[reassoc] theorem root_square (h : Positive p) : root h ≫ root h = p :=
  h.has_root.choose_spec.2

end CatLib.CStarCategory
