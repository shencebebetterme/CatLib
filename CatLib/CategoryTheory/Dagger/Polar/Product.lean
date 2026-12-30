/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:44:57 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Natural

/-! # Polar factors of composable isomorphisms with commuting positive parts -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

theorem phase_cancel (f : X ≅ Y) : f.hom ≫ (phase f).inv = (modulus f).hom := by
  simp [phase]

theorem polar_unique (f u : X ≅ Y) (U : IsUnitaryIso u) (P : Positive (f.hom ≫ u.inv)) :
    (phase f).hom = u.hom := by
  have w : (modulus f).hom = f.hom ≫ u.inv := by
    apply (modulus_positive f).unique P
    rw [modulus_square]
    conv_rhs => rhs; rw [← P.adjoint]
    rw [DaggerCategory.dagger_comp,show dagger u.inv = u.hom from U.symm]
    simp
  apply (cancel_epi (modulus f).hom).mp
  rw [polar,w]
  simp

/-- The unitary part of a positive automorphism is the identity. -/
theorem phase_of_positive {e : X ≅ X} (h : Positive e.hom) :
    (phase e).hom = 𝟙 X :=
  polar_unique e (Iso.refl X) (DaggerCategory.dagger_id _) (by simpa using h)

/-- A unitary right factor between two positive automorphisms is trivial. -/
theorem Positive.eq_of_unitary_quotient {e f : X ≅ X} (he : Positive e.hom)
    (hf : Positive f.hom) (u : IsUnitaryIso (e.symm ≪≫ f)) : e = f := by
  have p := polar_unique f _ u (by simpa using he)
  rw [phase_of_positive hf] at p
  apply Iso.ext
  simpa using congrArg (fun g => e.hom ≫ g) p

theorem phase_product (f u : X ≅ Y) (g v : Y ≅ Z)
    (U : IsUnitaryIso u) (V : IsUnitaryIso v) (P : Positive (f.hom ≫ u.inv))
    (Q : Positive (g.hom ≫ v.inv))
    (h : (u.inv ≫ f.hom) ≫ (g.hom ≫ v.inv) = (g.hom ≫ v.inv) ≫ (u.inv ≫ f.hom)) :
    (phase (f ≪≫ g)).hom = u.hom ≫ v.hom := by
  apply polar_unique (f ≪≫ g) (u ≪≫ v) (IsUnitaryIso.trans U V)
  have R : Positive (u.inv ≫ f.hom) := by
    have k := P.sandwich u.inv
    rw [show dagger u.inv = u.hom from U.symm] at k
    simpa using k
  have t := (R.mul Q h).sandwich u.hom
  rw [U] at t
  simpa using t

theorem phase_unit (f : X ≅ Y) (h : IsUnitaryIso f) : (phase f).hom = f.hom := by
  apply polar_unique f f h
  rw [← h]; exact positive_square f.hom

theorem phase_pre (u : X ≅ Y) (U : IsUnitaryIso u) (f : Y ≅ Z) :
    (phase (u ≪≫ f)).hom = u.hom ≫ (phase f).hom := by
  apply phase_product u u f (phase f) U (phase_unitary f)
  · rw [← U]; exact positive_square u.hom
  · rw [phase_cancel]; exact modulus_positive f
  · simp

theorem phase_post (f : X ≅ Y) (v : Y ≅ Z) (V : IsUnitaryIso v) :
    (phase (f ≪≫ v)).hom = (phase f).hom ≫ v.hom := by
  apply phase_product f (phase f) v v (phase_unitary f) V
  · rw [phase_cancel]; exact modulus_positive f
  · rw [← V]; exact positive_square v.hom
  · simp

end CatLib.CStarCategory
