/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:24:27 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Transport
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section

/-! # Vertical arrows of the categorical cylinder -/

noncomputable section
namespace CategoryTheory.Prod
open scoped CategoryTheory.Prod
universe t r
variable (I : Type t) [Category.{r} I]

/-- The interval between the two inclusions of the base. -/
def interval : sectL I (0 : Fin 2) ⟶ sectL I (1 : Fin 2) where
  app i := 𝟙 i ×ₘ homOfLE (by decide)
  naturality i j f := by
    ext
    · exact (Category.comp_id f).trans (Category.id_comp f).symm
    · apply Subsingleton.elim

/-- The canonical contraction from the bottom to the identity. -/
def fromBottom : fst I (Fin 2) ⋙ sectL I (0 : Fin 2) ⟶ 𝟭 _ where
  app i := 𝟙 i.1 ×ₘ homOfLE (Fin.zero_le _)
  naturality i j f := by
    ext
    · exact (Category.comp_id f.1).trans (Category.id_comp f.1).symm
    · apply Subsingleton.elim
end CategoryTheory.Prod

namespace CatLib.CategoricalGroup.Pentagon.Diagram
open CategoryTheory MonoidalCategory
universe v u w b c t r
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S} {J : Type t} [Category.{r} J] (x : D.Diagram (J × Fin 2))

/-- A trivialization along the interval extends to the contraction. -/
def fromBottomIso (v : ∀ i, x.obj ((Prod.interval J).app i) ≅ 𝟙_ C)
    (i : J × Fin 2) : x.obj ((Prod.fromBottom J).app i) ≅ 𝟙_ C := by
  rcases i with ⟨i, j⟩
  by_cases hj : j = 0
  · subst j
    exact x.identityIso (i,0)
  · have e : j = 1 := by omega
    subst j
    exact v i
end CatLib.CategoricalGroup.Pentagon.Diagram
