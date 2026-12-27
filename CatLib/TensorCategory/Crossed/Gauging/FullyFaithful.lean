/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:08:18 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.Equivariantization
public import CatLib.TensorCategory.Equivariantization.TransformationDescent

/-! # Local full faithfulness of gauging

The comparison on Rep(G) is exactly what is needed for the descent
of a monoidal natural transformation through equivariantization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging

open CategoryTheory Bicategory EquivariantObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  [Fintype G] [NeZero (Fintype.card G : k)]
  (X Y : Crossed.{v,w} k G)

instance gauging_faithful : ((gauging k G).mapFunctor X Y).Faithful where
  map_injective {F H} {a b} e := by
    apply Crossed.Cell.ext
    apply (forget_generates G X.carrier).natTrans_ext
    intro Z
    exact congrArg (fun t : Crossed.gaugedHom F ⟶ Crossed.gaugedHom H =>
      (t.hom.app Z).hom) e

instance gauging_full : ((gauging k G).mapFunctor X Y).Full where
  map_surjective {F H} a := by
    let t : Crossed.gaugedHom F ⟶ Crossed.gaugedHom H := a
    obtain ⟨b,h,e⟩ := exists_mapTransformation (k := k) F.toModuleFunctor H.toModuleFunctor
      F.lineator H.lineator t.hom t.monoidal t.comm
    exact ⟨⟨b,h⟩, Marked.Cell.ext e⟩

end CatLib.Gauging
