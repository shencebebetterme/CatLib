/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:15:40 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Embedding
public import CatLib.TwoCategory.Modules.Finiteness
public import CatLib.TwoCategory.Modules.Generator
public import CatLib.TwoCategory.Modules.MoritaLoops
public import CatLib.TwoCategory.StateSum.Pivotal.DeloopingSurface
public import CatLib.TensorCategory.Ribbon.Spherical

/-! # A pivotal obstruction for completion by module categories

The regular embedding of the one-object bicategory of the center
is locally an equivalence and generates by condensations. If the original
category has no pivot but its center has a spherical pivot, the planar
adjunctions have equal closures on the source and cannot extend to the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory StateSum
universe u

/-- The only object of a fusion category's delooping is simple. -/
theorem single_simple (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    (X : MonoidalSingleObj C) : SimpleObject X :=
  FusionCategory.simpleUnit k (C := C)

/-- A fusion category deloops to a finite presemisimple bicategory. -/
theorem single_finitePresemisimple (k : Type*) [Field k]
    (C : Type*) [Category* C] [FusionCategory k C] :
    FinitePresemisimple k (MonoidalSingleObj C) where
  toLocallyFiniteSemisimple := inferInstance
  toHasAdjoints := inferInstance
  decomposition X := ⟨1, fun _ => X, fun _ => single_simple k C X, ⟨DirectSum.singleton X⟩⟩
  finiteSimples := by
    let pt := MonoidalSingleObj.star C
    refine ⟨1, fun _ => pt, fun _ => single_simple k C pt, fun Y _ => ⟨0,?_⟩⟩
    cases Y
    exact ⟨Bicategory.Equivalence.id pt⟩

namespace ModCat
attribute [local instance] FusionCategory.center FusionCenter.centerRigid
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]
local notation "S" => MonoidalSingleObj.star (Center C)

/-- A spherical pivot on the center gives compatible planar adjunctions
with equal closures on its delooping. The regular embedding generates
the target by condensations, yet that target has no compatible planar pivot. -/
structure CenterCompletionObstruction : Prop where
  source : FinitePresemisimple k (MonoidalSingleObj (Center C))
  ribbon : Nonempty (RibbonStructure (Center C))
  coherent : Nonempty (Gray.Coherent (Gray.Braided.unitors (Center C)))
  spherical : ∃ p : PivotalStructure (Center C), p.IsSpherical ∧
    Nonempty (Compatible (deloop p)) ∧ DeloopingSurface.FourClosures p ∧
    ∀ {f : S ⟶ S} (u : f ⟶ f),
      ((deloop p).dual f).left u = ((deloop p).dual f).right u
  regular : ∃ E : CondensationEmbedding (MonoidalSingleObj (Center C))
    (ModCat.{u,u+1} k (Center C)), E.functor = embedding k (Center C)
  target : FinitePresemisimple k (ModCat.{u,u+1} k (Center C))
  obstruction : ¬ ∃ P : Planar (ModCat.{u,u+1} k (Center C)), Nonempty (Compatible P)

/-- The obstruction in Corollary 3.1, conditional on the two properties
of the fusion category used there. -/
theorem center_completion_obstruction (h : ¬ AdmitsPivotalStructure C)
    (p : PivotalStructure (Center C)) (hp : p.IsSpherical) :
    CenterCompletionObstruction k C where
  source := single_finitePresemisimple k (Center C)
  ribbon := ⟨FusionCenter.ribbonOfSphericalPivot k p hp⟩
  coherent := ⟨Gray.Braided.coherent (Center C)⟩
  spherical := ⟨p, hp, ⟨deloopCompatible p⟩,
    (DeloopingSurface.fourClosures_iff p).mpr (p.isTraceSpherical_of_isSpherical k hp),
    (deloop_trace_iff p).mpr (p.isTraceSpherical_of_isSpherical k hp)⟩
  regular := ⟨condensationEmbedding k (Center C), rfl⟩
  target := finitePresemisimple k (Center C)
  obstruction := no_planar_center k C h

end ModCat
end CatLib.TwoCategory
