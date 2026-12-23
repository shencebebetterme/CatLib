/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:36:47 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Modularization.Lifting
public import CatLib.TensorCategory.ExactSequence.Centrality.Modularization.Square
public import CatLib.FusionCategory.Deligne.CenterCriterion
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.TensorCategory.Deequivariantization.Modularization

/-! # Identifying a braided exact row with the modularization of the kernel centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {A B C D E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    [BraidedFusionCategory k E] [BraidedCategory A]
    (i : B ⥤ C) [i.Monoidal] [i.Additive] [i.Linear k] (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [IsTensorFunctor k F]
    (H : A ⥤ E) [H.Braided] [H.Additive] [H.Linear k]
    (U : E ⥤ Center D) [U.Braided] [U.Additive] [U.Linear k]
    (M : E ⥤ Center C) [M.Braided] [M.Additive] [M.Linear k]

local notation "J" => H ⋙ M
local notation "V" => M ⋙ Center.forget C

/-- A braided presentation of the first row. The two image identities identify
its source and middle term inside the original center, independently of models. -/
structure Modularization : Prop where
  exact : TensorExactSequence H U
  full : M.Full
  faithful : M.Faithful
  transparent : ∀ X, tensorKernel U X ↔ ∀ Y, Centralizes X Y
  lift : ∀ Z, (J).essImage Z ↔ tensorKernel (RelativeCenter.push F) Z
  centralizer : ∀ Z, M.essImage Z ↔ ∀ X, tensorKernel (RelativeCenter.push F) X → Centralizes X Z
  left : ∃ (e : A ≌ B) (_ : e.functor.Additive) (_ : e.functor.Linear k)
    (_ : e.functor.Monoidal), MonoidallyIsomorphic (e.functor ⋙ i) ((J) ⋙ Center.forget C)
  middle : DominantBySubobjects (V)
  right : DominantBySubobjects (Center.forget D)
  square : MonoidallyIsomorphic ((V) ⋙ F) (U ⋙ Center.forget D)

local instance centerBraided (T : Type*) [Category* T] [FusionCategory k T] :
    BraidedFusionCategory k (Center T) := .ofExisting k _

theorem modularization_of_dimension [M.Full] [M.Faithful]
    (s : TensorExactSequence i F) (r : TensorExactSequence H U)
    (t : ∀ X, tensorKernel (RelativeCenter.push F) ((J).obj X))
    (d : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := A) k *
      fusionGlobalFPDim (C := D) k)
    (m : DominantBySubobjects (V))
    (q : MonoidallyIsomorphic ((V) ⋙ F) (U ⋙ Center.forget D)) :
    Modularization k i F H U M := by
  let := r.full
  let := r.faithful
  obtain ⟨b,l⟩ := RelativeCenter.lift_exact k (J) s.dominant t d
  have tr := Deequivariantization.kernel_iff_transparent (k := k) U r.dominant.dominant
    (isMugerNondegenerate_center k)
  refine ⟨r,inferInstance,inferInstance,tr,l,?_,RelativeCenter.lift_comparison k (J) s b,
    m,EquivariantObject.CenterAction.center_dominant k,q⟩
  have comm (X : A) (Y : E) : Centralizes ((J).obj X) (M.obj Y) :=
    (centralizes_map_iff M _ _).mpr ((tr _).mp (r.trivial X) Y)
  have dim : fusionGlobalFPDim (C := A) k * fusionGlobalFPDim (C := E) k =
      fusionGlobalFPDim (C := Center C) k := by
    rw [(fusion_iff k r.dominant r.trivial).mp r,globalFPDim_center,globalFPDim_center,d]
    ring
  intro Z
  rw [FusionImage.centralizer_of_globalFPDim k (J) (.ofFullyFaithful _) M (.ofFullyFaithful _)
    (isMugerNondegenerate_center k) comm dim Z]
  refine ⟨fun h X x => ?_,fun h X => h _ (t X)⟩
  obtain ⟨Y,⟨e⟩⟩ := (l X).mpr x
  exact ((h Y).symm.of_mono_right e.inv).symm

end CatLib.TensorExactSequence
