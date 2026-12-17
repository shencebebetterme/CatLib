/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:30:07 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SeparatedPresentation

/-! # Splitting a quotient of two disjoint blocks (EGNO 7.6.7)

The images of the two summands generate the quotient. A relation between
their inclusions factors through an object common to both Serre classes,
so their sum remains direct.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M] {S T : ObjectProperty M}
    [S.IsSerreClass] [T.IsSerreClass] (disj : ∀ X, S X → T X → IsZero X)

include disj

/-- Orthogonality follows by applying quotient and subobject closure to the image. -/
theorem hom_eq_zero_of_disjoint_classes {A B : M} (a : S A) (b : T B) (u : A ⟶ B) :
    u = 0 := by
  have hz := disj (image u) (S.prop_of_epi (factorThruImage u) a) (T.prop_of_mono (image.ι u) b)
  rw [← image.fac u, hz.eq_zero_of_src (image.ι u), comp_zero]

/-- A relation between monomorphisms from disjoint classes is zero. -/
theorem mono_desc_of_disjoint_classes {A B X : M} (a : S A) (b : T B)
    (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j] : Mono (biprod.desc i j) := by
  apply Preadditive.mono_of_cancel_zero
  intro W f h
  rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at h
  let u := f ≫ biprod.fst ≫ i
  let l : MonoFactorisation u := { I := A, m := i, e := f ≫ biprod.fst, fac := Category.assoc .. }
  let r : MonoFactorisation u := {
    I := B, m := j, e := -(f ≫ biprod.snd)
    fac := by rw [Preadditive.neg_comp, ← eq_neg_of_add_eq_zero_left h, Category.assoc] }
  have hz := disj (image u) (S.prop_of_mono (image.lift l) a) (T.prop_of_mono (image.lift r) b)
  have hu : (f ≫ biprod.fst) ≫ i = 0 := by
    rw [Category.assoc]
    exact (image.fac u).symm.trans (by rw [hz.eq_zero_of_src (image.ι u), comp_zero])
  rw [hu, zero_add] at h
  apply biprod.hom_ext
  · exact (cancel_mono i).mp (by simpa using hu)
  · exact (cancel_mono j).mp (by simpa using h)

/-- The two images give a binary biproduct decomposition of the quotient. -/
theorem HasSeparatedPresentation.split {X : M} (pres : HasSeparatedPresentation S T X) :
    ∃ A B : M, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B) := by
  obtain ⟨A, B, _, _, a, b, p, hp⟩ := pres
  let f : A ⟶ X := biprod.inl ≫ p
  let g : B ⟶ X := biprod.inr ≫ p
  have l := S.prop_of_epi (factorThruImage f) a
  have r := T.prop_of_epi (factorThruImage g) b
  let d := biprod.desc (image.ι f) (image.ι g)
  have md : Mono d := mono_desc_of_disjoint_classes disj l r _ _
  have ed : Epi d := by
    apply epi_of_epi_fac (f := biprod.map (factorThruImage f) (factorThruImage g)) (h := p)
    apply biprod.hom_ext'
    · simp [d, f]
    · simp [d, g]
  have := isIso_of_mono_of_epi d
  exact ⟨_, _, l, r, ⟨(asIso d).symm⟩⟩

end CatLib
