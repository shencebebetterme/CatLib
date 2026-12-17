/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:56:59 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepBraided
public import CatLib.TensorCategory.Equivariantization.RepFullyFaithful
public import CatLib.TensorCategory.Equivariantization.Abelian
public import CatLib.FusionCategory.Center.Linear

/-!
# Linearity of the canonical representation embedding

The formulas on columns imply additivity and `k`-linearity for any
realization of the central functor `Repₖ(G) ⥤ Z(Cᴳ)` with a frame.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] {C : Type*} [Category* C]
    [MonoidalCategory C] [Abelian C] [Linear k C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C] [MonoidalPreadditive C]

namespace RepFrame
variable {K : FDRep k G ⥤ Center (EquivariantObject G C)} [K.Monoidal] (a : RepFrame K)

include a in
/-- An additive law on columns gives `K(f+g) = K(f) + K(g)`. -/
theorem additive : K.Additive where
  map_add {V W f g} := by
    apply Center.ext
    apply Hom.ext
    change (K.map (f + g)).f.hom = (K.map f).f.hom + (K.map g).f.hom
    apply a.hom_ext V
    intro v
    rw [Preadditive.comp_add, a.naturality, a.naturality, a.naturality]
    exact (a.ι W).map_add (f.hom.hom.hom v) (g.hom.hom.hom v)

include a in
/-- Compatibility with scalars on the columns implies `k`-linearity. -/
theorem linear [∀ g : G, (act C g).Linear k] [MonoidalLinear k C] : K.Linear k where
  map_smul {V W} f r := by
    apply Center.ext
    apply Hom.ext
    change (K.map (r • f)).f.hom = r • (K.map f).f.hom
    apply a.hom_ext V
    intro v
    rw [Linear.comp_smul, a.naturality, a.naturality]
    exact (a.ι W).map_smul r (f.hom.hom.hom v)

end RepFrame

namespace RegularRep
variable (k G C) [HasFiniteBiproducts C] [∀ g : G, (act C g).Linear k] [MonoidalLinear k C]

instance functorAdditive : (functor k G C).Additive := (frame k G C).additive
instance functorLinear : (functor k G C).Linear k := (frame k G C).linear

end RegularRep
end CatLib.EquivariantObject
