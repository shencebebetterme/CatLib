/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:49:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedReindex
public import CatLib.FusionCategory.Grading.LiftDescent

/-! # Relabelling a homogeneous presentation of a lifted extension

Only the group labels change. The functor on pieces, its tensorator,
and the passages of neutral objects are preserved.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe u
variable {k G H : Type u} [Field k] [Group G] [Group H]
    {M : Type (u+1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {J : C ⥤ M} {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]

namespace HomogeneousSystem

/-- An isomorphism of groups changes the degree map, with the same
multiplication and the same finite models in the corresponding fibers. -/
def reindex (S : HomogeneousSystem k G M) (e : H ≃* G) : HomogeneousSystem k H M where
  degree m := e.symm (S.degree m)
  mul x y := by rw [S.mul,map_mul]
  orthogonal f h := S.orthogonal f fun q => h (congrArg e.symm q)
  models g := by
    have h : GradedAdjoints.fiber (fun m => e.symm (S.degree m)) g =
        GradedAdjoints.fiber S.degree (e g) := funext fun _ => propext e.symm_apply_eq
    rw [h]
    exact S.models (e g)
  unit := S.unit
  right m hm := S.right m ((e.symm_apply_eq.mp hm).trans e.map_one)
  left m hm := S.left m ((e.symm_apply_eq.mp hm).trans e.map_one)
  cover g := by
    obtain ⟨B,U,p,q,w⟩ := S.cover (e g)
    exact ⟨B,U,e.symm_apply_eq.mpr (p.trans (map_inv e g).symm),e.symm_apply_eq.mpr q,w⟩

variable {S : HomogeneousSystem k G M}

/-- The same passages indexed by the corresponding new degrees. -/
def Passages.reindex (w : S.Passages J L) (e : H ≃* G) :
    (S.reindex e).Passages J (Discrete.monoidalFunctor e.toMonoidHom ⋙ L) :=
  fun h Z => w (e.symm_apply_eq.mp h) Z

variable [IsAlgClosed k]

/-- Reindexing preserves the tensor generators and their functor. -/
def Realization.reindex {D : Type (u+1)} [Category.{u} D] [FusionCategory k D]
    [Fintype (SimpleClass D)] {γ : FusionGrading k D G}
    (r : S.Realization γ) (e : H ≃* G) : (S.reindex e).Realization (γ.reindex e) where
  toTensorGenerators := r.toTensorGenerators
  preserves m := (γ.reindex_component e _ _).mpr (by
    change γ.component k D (e (e.symm (S.degree m))) _
    rw [e.apply_symm_apply]
    exact r.preserves m)

end HomogeneousSystem

section
variable {k : Type u} [Field k] [IsAlgClosed k] {G H : Type*} [Group G] [Group H]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]

theorem BraidedCrossedExtension.reindex_markedHalf (X : BraidedCrossedExtension k G C)
    (e : H ≃* G) (W : C) (Z : X.total.carrier) :
    (((X.reindex e).markedHalf W).β Z) = (X.markedHalf W).β Z := by
  let := X.total.crossing.neutralBraided
  exact X.total.reindex_neutralIso e (X.marking.equiv.functor.obj W).property Z

theorem LiftedExtension.reindex_crossing (X : LiftedExtension L) (e : H ≃* G)
    {a : H} {m : X.extension.total.carrier}
    (h : (X.reindex e).extension.total.grading.component k _ a m) (Z : C) :
    ((X.reindex e).lift.toCrossing (X.reindex e).extension.total.crossing).iso h Z =
      (X.lift.toCrossing X.extension.total.crossing).iso
        ((X.extension.total.grading.reindex_component e a m).mp h) Z := by
  change _ ≪≫ whiskerRightIso (((X.reindex e).lift.iso a).app Z) m = _
  rw [X.reindex_iso]
  rfl

end

namespace HomogeneousSystem.Realization
attribute [local instance] Abelian.hasFiniteBiproducts
variable {S : HomogeneousSystem k G M} [IsAlgClosed k] [J.Monoidal]
    {X : LiftedExtension L} (r : S.Realization X.extension.total.grading)
    {i : J ⋙ r.functor ≅ X.extension.inclusion} [i.hom.IsMonoidal]
    {w : S.Passages J L} {b : ∀ W, HalfBraiding (J.obj W)}

/-- The same presentation realizes the reindexed extension, with one
comparison for both the central marking and the prescribed lift. -/
theorem exists_reindex (e : H ≃* G)
    (hi : PreservesHalfBraiding r.functor i b X.extension.markedHalf)
    (hl : r.PreservesLift (X := X) i w) :
    ∃ (s : (S.reindex e).Realization (X.reindex e).extension.total.grading)
      (j : J ⋙ s.functor ≅ (X.reindex e).extension.inclusion),
      j.hom.IsMonoidal ∧
      PreservesHalfBraiding s.functor j b (X.reindex e).extension.markedHalf ∧
      s.PreservesLift (X := X.reindex e) j (w.reindex e) := by
  let u := X.extension.reindexInclusionIso e
  let : u.hom.IsMonoidal := inferInstanceAs (X.extension.reindexInclusionIso e).hom.IsMonoidal
  let j : J ⋙ r.functor ≅ (X.reindex e).extension.inclusion := i
  have hj : j.hom.IsMonoidal := by
    have d : i.hom ≫ u.inv = j.hom := Category.comp_id i.hom
    rw [← d]
    infer_instance
  refine ⟨r.reindex e,j,hj,?_,?_⟩
  · intro W Z
    erw [X.extension.reindex_markedHalf e W (r.functor.obj Z)]
    exact hi W Z
  · intro a m h Z
    unfold LiftedExtension.crossing
    rw [X.reindex_crossing e]
    exact hl (e.symm_apply_eq.mp h) Z

end HomogeneousSystem.Realization
end CatLib
