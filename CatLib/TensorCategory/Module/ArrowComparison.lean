/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:24:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionSquare

/-! # Comparing monoidal arrows through models of their targets -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {A B D U V : Type*} [Category* A] [Category* B] [Category* D]
    [Category* U] [Category* V] [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalCategory D] [MonoidalCategory U] [MonoidalCategory V]
    (b : B ≌ U) (d : D ≌ V) [b.functor.Monoidal] [d.functor.Monoidal]
    (F : A ⥤ B) (G : A ⥤ D) (P : A ⥤ U) (Q : A ⥤ V) (T : U ⥤ V)
    [F.Monoidal] [G.Monoidal] [P.Monoidal] [Q.Monoidal] [T.Monoidal]
    (s : F ⋙ b.functor ≅ P) (t : G ⋙ d.functor ≅ Q) (u : P ⋙ T ≅ Q)
    [s.hom.IsMonoidal] [t.hom.IsMonoidal] [u.hom.IsMonoidal]

include s t u in
theorem compare_arrow :
    letI : d.inverse.Monoidal := d.inverseMonoidal
    ∃ w : F ⋙ b.functor ⋙ T ⋙ d.inverse ≅ G, w.hom.IsMonoidal := by
  let : d.inverse.Monoidal := d.inverseMonoidal
  let : d.unitIso.inv.IsMonoidal := inferInstance
  let z := Functor.isoWhiskerRight s T ≪≫ u ≪≫ t.symm
  let w := (Functor.associator F b.functor (T ⋙ d.inverse)).symm ≪≫
    (Functor.associator (F ⋙ b.functor) T d.inverse).symm ≪≫
    Functor.isoWhiskerRight z d.inverse ≪≫
    Functor.associator G d.functor d.inverse ≪≫
    Functor.isoWhiskerLeft G d.unitIso.symm ≪≫ Functor.rightUnitor G
  refine ⟨w,?_⟩
  simp only [w,z,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

end CatLib.ExtensionLift
