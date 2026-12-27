/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:19:48 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Kan
public import CatLib.AlgebraicTopology.Realization.HomotopyGroups

@[expose] public section

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite


namespace Pentagon
variable (D) (t : S.Pairing (𝟙_ C) (𝟙_ C) (𝟙_ C)) (ht : S.hom t = (λ_ (𝟙_ C)).hom)

include ht in
theorem unit_cell : Nonempty (S.Cell t t t t) := by
  rw [S.square, ht]
  monoidal

/-- Fix the regular triangle and start with any compatible reassociation. -/
def rawUnit : PreSimplex S (Fin 1) where
  edge _ _ _ := 𝟙_ C
  triangle _ _ := t
  tetrahedron _ _ _ := Classical.choice (unit_cell t ht)

/-- A single scalar correction forces the pentagon at the unique vertex. -/
def vertex (t : S.Pairing (𝟙_ C) (𝟙_ C) (𝟙_ C)) (ht : S.hom t = (λ_ (𝟙_ C)).hom) : D.Simplex (Fin 1) where
  toPreSimplex := (rawUnit t ht).rescale (fun _ _ _ _ => D.defect (rawUnit t ht) 0 0 0 0 0)
  pentagon := by
    intro i j l m n p q r s
    rw [D.rescale _ _ p q r s]
    have := Subsingleton.elim i 0
    subst i
    have := Subsingleton.elim j 0
    subst j
    have := Subsingleton.elim l 0
    subst l
    have := Subsingleton.elim m 0
    subst m
    have := Subsingleton.elim n 0
    subst n
    rw [← mul_div_assoc, ← mul_assoc, div_self']

/-- Connectedness is independent of the chosen vertex. -/
theorem pathConnected (v : D.nerve.obj (op ⦋0⦌)) :
    PathConnectedSpace (SSet.toTop.obj D.nerve) :=
  SSet.pathConnectedSpace_toTop (v := v) (exists_δ_eq v)

end Pentagon
end CatLib.CategoricalGroup
