/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:35:12 +08:00
-/
import CatLib.TensorCategory.Equivariantization.RepFrame
import CatLib.TensorCategory.Deequivariantization.CentralVectors

/-! # Comparing copower models in the actual center of an equivariantization -/

open CategoryTheory CatLib CatLib.EquivariantObject

universe u
variable {k G : Type u} [Field k] [Group G] {D : Type*} [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [CategoricalGroupAction G D] [MonoidalGroupAction G D]
    {K H : FDRep k G ⥤ Center (EquivariantObject G D)} [K.Monoidal] [H.Monoidal]
    (a : RepFrame K) (b : RepFrame H)

include a in
example [Limits.HasFiniteBiproducts D] (V : FDRep k G) :
    IsSumOfTensorUnits (K.obj V).1.obj := a.isSumOfTensorUnits V

example [MonoidalPreadditive D] : (a.iso b).hom.IsMonoidal := inferInstance

example [MonoidalPreadditive D] (V : FDRep k G) (v : V) :
    a.ι V v ≫ ((a.iso b).hom.app V).f.hom = b.ι V v := a.ι_iso_hom b V v

#print axioms RepFrame.basisIso
#print axioms RepFrame.compare_equivariant
#print axioms RepFrame.centralIso
#print axioms RepFrame.iso_monoidal
#print axioms RepFrame.iso_hom_unique
#print axioms CatLib.CentralMonObj.tensorQuotient_free_μ
#print axioms CatLib.CentralMonObj.free_tensor_vector
#print axioms CatLib.CentralMonObj.vector_central
