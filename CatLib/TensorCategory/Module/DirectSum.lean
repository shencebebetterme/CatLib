/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:25:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.ProductAction
public import CatLib.CategoryTheory.Abelian.ProductLength

/-! # Direct sums of module categories (EGNO 7.3.4)

Use `open scoped CatLib.AbelianProduct CatLib.ModuleDirectSum` for
the componentwise abelian, linear and module structures on `M × N`.
-/

@[expose] public section
namespace CatLib.ModuleDirectSum

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped CatLib.AbelianProduct
set_option backward.isDefEq.respectTransparency false

variable (C M N : Type*) [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [Abelian C] [Abelian M] [Abelian N]

/-- The componentwise action on the product is bilinear and exact in the
acting object. Finite length is given by concatenating the two filtrations. -/
scoped instance linearModuleCategory (k : Type*) [Field k] [Linear k C] [Linear k M]
    [Linear k N] [LinearModuleCategory C M k] [LinearModuleCategory C N k] :
    LinearModuleCategory C (M × N) k where
  toLocallyFinite := AbelianProduct.locallyFinite k M N
  additive_left x := {
    map_add := fun {_ _ f g} => Prod.hom_ext
      ((actionLeft M x).map_add (f := f.1) (g := g.1))
      ((actionLeft N x).map_add (f := f.2) (g := g.2)) }
  linear_left x := {
    map_smul f r := Prod.hom_ext
      ((actionLeft M x).map_smul r f.1) ((actionLeft N x).map_smul r f.2) }
  linear_right m := {
    map_smul f r := Prod.hom_ext
      ((actionRight C m.1).map_smul r f) ((actionRight C m.2).map_smul r f) }
  leftExact_right m := by
    rw [actionRight_eq]
    exact ⟨fun _ _ _ => AbelianProduct.preservesLimitsOfShape _ _⟩
  rightExact_right m := by
    rw [actionRight_eq]
    exact ⟨fun _ _ _ => AbelianProduct.preservesColimitsOfShape _ _⟩

omit [Abelian C] [Abelian M] [Abelian N] in
/-- Direct sums also preserve the projectivity condition of Definition 7.5.1. -/
theorem isExactModuleAction (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N) :
    IsExactModuleAction C (M × N) := by
  intro P hp m
  have := hM P hp m.1
  have := hN P hp m.2
  constructor
  intro X Y f g hg
  obtain ⟨l, r⟩ := (AbelianProduct.epi_iff g).mp hg
  exact ⟨⟨Projective.factorThru f.1 g.1, Projective.factorThru f.2 g.2⟩,
    Prod.hom_ext (Projective.factorThru_comp _ _) (Projective.factorThru_comp _ _)⟩

end CatLib.ModuleDirectSum
