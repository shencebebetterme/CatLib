/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:00:34 +08:00
-/
import CatLib.TwoCategory.Local.TwoVect.Sums

/-! Testing the lifted sum with the original 1-cells as legs. -/

namespace TwoVectLocalSumsTests
open CategoryTheory CatLib CatLib.TwoCategory CatLib.TwoCategory.TwoVect
open BraidedModCat
universe v u w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type t} [Category.{v} C] [MultifusionCategory k C] [BraidedCategory C]
  {n : ℕ} {D : Fin n → BraidedModCat.{v,u} k C} {M : BraidedModCat.{v,u} k C}
  (p : CatLib.TwoCategory.DirectSum (fun i => (D i).base) M.base)
  (hπ : ∀ i, preserves M (D i) (p.π i))
  (hι : ∀ i, preserves (D i) M (p.ι₀ i))

example (i : Fin n) : ((liftDirectSum p hπ hι).π i).obj = p.π i := rfl
example (i : Fin n) : ((liftDirectSum p hπ hι).ι₀ i).obj = p.ι₀ i := rfl
example (Z : BraidedModCat.{v,u} k C) (F : ∀ i, Z ⟶ D i) (i : Fin n) :
    Nonempty ((liftDirectSum p hπ hι).toProductCone.lift F ≫
      (liftDirectSum p hπ hι).π i ≅ F i) :=
  ⟨(liftDirectSum p hπ hι).toProductCone.liftπ F i⟩

#print axioms preserves_iff_project
#print axioms preserves_iff_restrict
#print axioms liftProductCone
#print axioms liftCoproductCocone
#print axioms liftDirectSum

end TwoVectLocalSumsTests
