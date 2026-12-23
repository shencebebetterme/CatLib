/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:34:56 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Modularization.Dimension
public import CatLib.TensorCategory.ExactSequence.Centrality.Kernel
public import CatLib.CategoryTheory.Monoidal.Marking

/-! # Recognizing the central lift by dimension -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [FusionCategory k A] [TensorCategory k B] [FusionCategory k C] [FusionCategory k D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [IsTensorFunctor k F]
    (J : A ⥤ Center C) [J.Monoidal] [J.Additive] [J.Linear k] [J.Full] [J.Faithful]
local notation "U" => Center.forget C

omit [J.Faithful] in
/-- A fully faithful central lift of the right size exhausts the kernel, both
before and after forgetting its half-braidings. -/
theorem lift_exact (d : DominantBySubobjects F)
    (t : ∀ X, tensorKernel (push F) (J.obj X))
    (dim : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := A) k *
      fusionGlobalFPDim (C := D) k) :
    TensorExactSequence (J ⋙ U) F ∧ ∀ Z, J.essImage Z ↔ tensorKernel (push F) Z := by
  have triv {Z : Center C} (z : tensorKernel (push F) Z) : tensorKernel F Z.1 :=
    IsSumOfTensorUnits.map (forget F) z
  let : (J ⋙ U).Full := ⟨fun {X Y} f => by
    obtain ⟨g,e⟩ := kernel_full k (t X) (t Y) f
    refine ⟨J.preimage g,?_⟩
    rw [Functor.comp_map,J.map_preimage]
    exact e⟩
  have s := (TensorExactSequence.fusion_iff k (i := J ⋙ U) d (fun X => triv (t X))).mpr dim
  refine ⟨s,fun Z => ⟨?_,fun z => ?_⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    exact IsSumOfTensorUnits.iso (t X) ((push F).mapIso e)
  obtain ⟨X,⟨e⟩⟩ := (s.kernel Z.1).mpr (triv z)
  obtain ⟨f,h⟩ := kernel_full k (t X) z e.hom
  let : IsIso ((U).map f) := by change IsIso f.f; rw [h]; infer_instance
  let := isIso_of_reflects_iso f (U)
  exact ⟨X,⟨asIso f⟩⟩

omit [IsAlgClosed k] [F.Monoidal] [F.Additive] [IsTensorFunctor k F] [J.Full] in
/-- The vertical equivalence of the two kernels respects the specified inclusion. -/
theorem lift_comparison {i : B ⥤ C} [i.Monoidal] [i.Additive] [i.Linear k]
    (s : TensorExactSequence i F) (t : TensorExactSequence (J ⋙ U) F) :
    ∃ (e : A ≌ B) (_ : e.functor.Additive) (_ : e.functor.Linear k)
      (_ : e.functor.Monoidal) (j : e.functor ⋙ i ≅ J ⋙ U), j.hom.IsMonoidal := by
  let := t.full
  let := s.full
  let := s.faithful
  exact exists_marking_factor k _ _ fun Y => (t.kernel Y).trans (s.kernel Y).symm

end CatLib.RelativeCenter
