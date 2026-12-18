/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:42:29 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Word

/-! # Diagonal-square descent for finite braid images -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open ArtinBraid Functor.LaxMonoidal Functor.Monoidal
variable {k : Type*} [Field k] {A B C D : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory A] [BraidedCategory B]
  {F : A ⥤ D} [F.Monoidal] {G : B ⥤ D} [G.Monoidal] {X : A} {Y : B}

/-- Finiteness on the source of an intertwiner controls the restrictions
of all braids to its image, without an assumption on a complement. -/
theorem finite_restriction (u : F.obj X ⟶ G.obj Y) (v : G.obj Y ⟶ F.obj X)
    (h : F.map (β_ X X).hom ≫ pairMap u u = pairMap u u ≫ G.map (β_ Y Y).hom)
    (n : ℕ) (fin : Finite (rep X n).range) :
    (Set.range (fun b => repeatMap (v ≫ u) n ≫ (word G Y n).hom ≫
      G.map (rep Y n b).asIso.hom)).Finite := by
  apply finite_of_observation _ (rep X n) fin
  intro a b e
  have eq (t : GroupOn n) :
      repeatMap (v ≫ u) n ≫ (word G Y n).hom ≫ G.map (rep Y n t).asIso.hom =
      tensorMap v n ≫ (word F X n).hom ≫ F.map (rep X n t).asIso.hom ≫ pairedPower u n := by
    rw [repeat_comp,Category.assoc,← Category.assoc (tensorMap u n),← word_pair,
      Category.assoc,← pair_rep u h]
  exact (eq a).trans (by rw [e,← eq])

variable [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  (P : B ⥤ C) [P.Monoidal] [P.Faithful] (T : C × C ⥤ D) [T.Monoidal]

/-- Diagonal-square descent for braid images. Take a faithful tensor
functor P, a tensor exterior product T and one object X mapping into the
exterior square of P(Y). The image must contain the diagonal blocks of
some resolution of P(Y), and the two self-crossings must intertwine. -/
theorem finite_of_diagonal {J : Type*} [Fintype J]
    (p : J → (P.obj Y ⟶ P.obj Y)) (total : ∑ j, p j = 𝟙 _)
    (u : F.obj X ⟶ (P ⋙ Functor.diag C ⋙ T).obj Y)
    (v : (P ⋙ Functor.diag C ⋙ T).obj Y ⟶ F.obj X)
    (h : F.map (β_ X X).hom ≫ pairMap u u =
      pairMap u u ≫ (P ⋙ Functor.diag C ⋙ T).map (β_ Y Y).hom)
    (fix : ∀ j, T.map (p j ×ₘ p j) ≫ v ≫ u = T.map (p j ×ₘ p j))
    (faith : ∀ {Z : C} (f g : Z ⟶ Z),
      T.map (f ×ₘ f) = T.map (g ×ₘ g) → f ⊗ₜ[k] f = g ⊗ₜ[k] g)
    (n : ℕ) (fin : Finite (rep X n).range) : Finite (rep Y n).range := by
  let c := word P Y n
  let f (b : GroupOn n) := c.hom ≫ P.map (rep Y n b).asIso.hom ≫ c.inv
  suffices fs : (Set.range f).Finite by
    apply finite_of_observation (rep Y n) f fs
    intro i j e
    apply Aut.ext; apply Iso.ext; apply P.map_injective
    exact (cancel_epi c.hom).mp (by
      rw [← cancel_mono c.inv,Category.assoc,Category.assoc]
      exact e)
  apply descent T p total (v ≫ u) fix n f faith
  apply finite_of_observation _ _ (finite_restriction u v h n fin)
  intro i j e
  have eq (t : GroupOn n) :
      repeatMap (v ≫ u) n ≫ (powerIso T (P.obj Y) n).hom ≫ T.map (f t ×ₘ f t) =
      (repeatMap (v ≫ u) n ≫ (word (P ⋙ Functor.diag C ⋙ T) Y n).hom ≫
        (P ⋙ Functor.diag C ⋙ T).map (rep Y n t).asIso.hom) ≫ T.map (c.inv ×ₘ c.inv) := by
    rw [word_diagonal,Functor.comp_map,Functor.comp_map]
    simp only [Category.assoc,← T.map_comp]
    rfl
  exact (eq i).trans ((congrArg (fun z => z ≫ T.map (c.inv ×ₘ c.inv)) e).trans (eq j).symm)

end CatLib.DiagonalBraid
