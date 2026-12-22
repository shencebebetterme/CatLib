/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:22:01 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Decomposition
public import CatLib.FusionCategory.SuperWitt.Reverse
public import CatLib.FusionCategory.SuperWitt.Fullness
public import CatLib.FusionCategory.Witt.FreeLocalEmbedding
public import CatLib.FusionCategory.Dimension.LocalGlobal

/-! # Relative central induction over super vector spaces -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4400
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Model k)

section
variable {D : Type (u+1)} [Category.{u} D] [FusionCategory k D]
  (j : LinearBraidedEmbedding k X.C (Center D))
  (ff : ((X.base.F ⋙ j.F) ⋙ Center.forget D).FullyFaithful)

def relativeOver : Over k D where
  j := X.base.toLinearBraidedEmbedding.trans j
  faithfulUnderlying := ff

/-- A central embedding whose restriction to the base stays full after
forgetting lands in the relative center, over the same base. -/
def relativeEmbedding : Subcategory X (relativeOver X j ff).center := by
  let := FusionCategory.center k D
  let := BraidedFusionCategory.ofExisting k (Center D)
  let := SimpleClass.fintype k (Center D)
  let T := relativeOver X j ff
  let S := Complement.sub T.j
  have inc (V : X.C) : S.property (j.F.obj V) :=
    (Complement.mem T.j _).mpr fun W =>
      (j.centralizes V _).mpr (((X.base.transparent _).mp (X.base.F.obj_mem_essImage W) V).symm)
  exact ⟨j.restrict S.property inc,fun _ => Iff.rfl⟩

end

open CentralCondensation LocalModules
variable (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

/-- The underlying free module functor is fully faithful on super vector spaces. -/
def baseFree : (X.base.F ⋙ (rightModuleMonad A).free).FullyFaithful := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  have c (V : SVec k) := (X.base.transparent _).mp (X.base.F.obj_mem_essImage V) A
  let H := freeOn X.base.F A c
  let l : H.FullyFaithful := (TensorFunctor.full_of_superCenter (sVec k).base H).some
  exact l.comp (Functor.FullyFaithful.ofFullyFaithful (IsLocalModule A).ι)

/-- The central lift of free induction is a braided embedding. -/
def centralInduction :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := RightModules.fusion k A h
    LinearBraidedEmbedding k X.reverse.C (Center (RightModules A)) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := FusionCategory.center k (RightModules A)
  let := BraidedFusionCategory.ofExisting k (Center (RightModules A))
  let F : X.reverse.C ⥤ Center (RightModules A) := induction A
  let : F.Additive := inductionAdditive k A
  let : F.Linear k := inductionLinear k A
  let : F.Braided := inductionBraided A
  exact { F := F, ff := (TensorFunctor.full_of_superCenter X.reverse.base F).some }

def inductionOver :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := RightModules.fusion k A h
    ((X.reverse.base.F ⋙ (centralInduction X A h).F) ⋙
      Center.forget (RightModules A)).FullyFaithful := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  exact (baseFree X A h).ofIso (Functor.isoWhiskerLeft X.base.F (inductionForgetIso A).symm)

end CatLib.SuperWitt