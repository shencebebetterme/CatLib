/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:20:54 +08:00
-/
import CatLib.TensorCategory.Equivariantization.RepNaturality
import CatLib.TensorCategory.Equivariantization.RepLinear

/-! A linear tensor functor with monoidal lineators induces a square over `Repₖ(G)`. -/

open CategoryTheory MonoidalCategory CatLib CategoricalGroupAction EquivariantObject
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
noncomputable section

universe u
variable (k : Type u) [Field k] {G : Type u} [Group G] {C D : Type*} [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    [MonoidalCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalCategory D] [Abelian D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [MonoidalGroupAction G C] [∀ g : G, (act C g).Linear k]
    [MonoidalGroupAction G D] [∀ g : G, (act D g).Linear k]
    (F : ModuleFunctor (Discrete G) C D)
    [F.toFunctor.Monoidal] [F.toFunctor.Additive] [F.toFunctor.Linear k]
    (hF : ∀ g : G, (lineatorIso F.toFunctor g).hom.IsMonoidal)

example :
    letI := mapFunctorMonoidal F hF
    CentralSquare (RegularRep.functor k G C) (RegularRep.functor k G D) (mapFunctor F) :=
  RegularRep.centralSquare F k hF

example : (mapFunctor F).Linear k := inferInstance

#print axioms CatLib.EquivariantObject.translate_map
#print axioms CatLib.EquivariantObject.mapIdIso_monoidal
#print axioms CatLib.EquivariantObject.mapCompIso_monoidal
#print axioms CatLib.EquivariantObject.RegularRep.comparison_monoidal
#print axioms CatLib.EquivariantObject.RegularRep.centralSquare
#print axioms CatLib.EquivariantObject.RegularRep.comparison_transformation
#print axioms CatLib.EquivariantObject.RegularRep.comparison_id
#print axioms CatLib.EquivariantObject.RegularRep.comparison_comp
