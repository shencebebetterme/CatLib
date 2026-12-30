/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:46:38 +08:00
-/
module

public import CatLib.FusionCategory.EtaleDecomposition
public import CatLib.FusionCategory.EtaleImage
public import CatLib.FusionCategory.CondensableVacuum
public import CatLib.TensorCategory.ExactSequence.Normal

/-! # Étale algebras in a braided exact sequence

If the quotient is completely anisotropic, every étale algebra belongs
to the kernel. A connected algebra may become disconnected under the
quotient functor, so we apply anisotropy to each connected component.
The kernel embedding then induces an equivalence of categories of
connected étale algebras, including their noninvertible maps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] [IsAlgClosed k] {B C D : Type*}
    [Category* B] [Category* C] [Category* D] [FusionCategory k D] [BraidedCategory D]

section Kernel
variable [MonoidalCategory C] [BraidedCategory C] {F : C ⥤ D} [F.Braided]
    {A : C} [MonObj A]

/-- Any braided tensor functor to a completely anisotropic fusion category
sends every étale algebra to a sum of tensor units. -/
theorem IsCompletelyAnisotropic.etale_kernel (h : IsCompletelyAnisotropic k D) (F : C ⥤ D)
    [F.Braided] (a : IsEtaleAlgebraObject A) : tensorKernel F A := by
  let := F.monObjObj A
  exact h.isSumOfTensorUnits (a.map F)

/-- Étale carriers descend through the kernel of the exact sequence. -/
theorem TensorExactSequence.essImage_of_etale [Abelian C] {i : B ⥤ C}
    (s : TensorExactSequence i F) (h : IsCompletelyAnisotropic k D)
    (a : IsEtaleAlgebraObject A) : i.essImage A :=
  (s.kernel A).mpr (h.etale_kernel F a)

end Kernel

namespace TensorExactSequence

variable [FusionCategory k B] [BraidedCategory B] [FusionCategory k C] [BraidedCategory C]
    {i : B ⥤ C} [i.Braided] [i.Additive] [i.Linear k] {F : C ⥤ D} [F.Braided]
    (s : TensorExactSequence i F) (h : IsCompletelyAnisotropic k D)

/-- Descent to the kernel preserves the entire category of connected étale algebras. -/
def etaleEquivalence :
    (condensableAlgebras k B).FullSubcategory ≌ (condensableAlgebras k C).FullSubcategory := by
  let := s.full
  let := s.faithful
  exact CondensableAlgebraClass.equivalenceOfEssImage i (.ofFullyFaithful i)
    (fun _ _ a => s.essImage_of_etale h a.1)

include s h in
/-- Descent recovers an actual algebra in the kernel and an isomorphism
of its image with the given algebra. -/
theorem etale_lift {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    ∃ M : Mon B, IsConnectedEtaleAlgebraObject k M.X ∧ Nonempty (i.mapMon.obj M ≅ Mon.mk A) := by
  let E := s.etaleEquivalence h
  let N : (condensableAlgebras k C).FullSubcategory := ⟨Mon.mk A,a⟩
  exact ⟨(E.inverse.obj N).obj, (E.inverse.obj N).property,
    ⟨(condensableAlgebras k C).ι.mapIso (E.counitIso.app N)⟩⟩

include s h in
/-- Over a completely anisotropic quotient, the middle category is
completely anisotropic exactly when the kernel is. -/
theorem completelyAnisotropic_iff : IsCompletelyAnisotropic k C ↔ IsCompletelyAnisotropic k B := by
  let := s.full
  let := s.faithful
  let e := CondensableAlgebraClass.orderIsoOfEssImage (k := k) i (.ofFullyFaithful i)
    (fun _ _ a => s.essImage_of_etale h a.1)
  rw [completelyAnisotropic_iff_subsingleton, completelyAnisotropic_iff_subsingleton]
  exact e.symm.toEquiv.subsingleton_congr

end TensorExactSequence
end CatLib
