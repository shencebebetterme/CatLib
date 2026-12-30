/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:09:15 +08:00
-/
module

public import CatLib.FusionCategory.AnisotropicQuotient
public import CatLib.FusionCategory.BraidedQuotient

/-! # The transparent étale kernel of a weakly terminal quotient

Weak terminality only tests transparent étale algebras, including when
the source is degenerate. On the target the corresponding condition is
complete anisotropy of the Müger center.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory TensorFunctor ClosedSimpleClasses
open scoped CategoryTheory.Obj Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

universe u v w z y
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]
    {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
    {Q : C ⥤ D} [Q.Braided] [Q.Additive] [Q.Linear k]

namespace IsWeaklyTerminalBraidedQuotient

/-- All transparent étale algebras become sums of units, without a
connectedness assumption. The construction transports the kernel of
the quotient by the largest transparent Tannakian subcategory. -/
theorem etale_kernel (h : IsWeaklyTerminalBraidedQuotient k Q) {A : C} [MonObj A]
    (et : IsEtaleAlgebraObject A) (tr : ∀ X, Centralizes X A) :
    tensorKernel Q A := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨G,g,fin,B,cat,fus,act,ten,br,E,_,ker⟩ :=
    Deequivariantization.etale_quotient k C
  obtain ⟨J,i,_⟩ := (E.weaklyTerminal_forget ker).comparison h
  exact ((ker A et tr).map J.equiv.functor).iso (i.app A)

/-- The identity quotient is weakly terminal if all connected transparent
étale algebras are trivial. -/
theorem of_trivial_transparent
    (h : ∀ (A : C) [MonObj A], IsConnectedEtaleAlgebraObject k A →
      (∀ X, Centralizes X A) → Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    IsWeaklyTerminalBraidedQuotient k (𝟭 C) := by
  obtain ⟨B,cat,fus,U,br,ad,lin,t⟩ := IsWeaklyTerminalBraidedQuotient.exists k C
  let := SimpleClass.fintype k C
  obtain ⟨R,⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k U
  let := a.rightAdjointLaxMonoidal
  obtain ⟨i⟩ := h _ (induced_condensable (k := k) a) (induced_transparent a)
  have eq : fusionFPDim k (R.obj (𝟙_ B)) = 1 :=
    (fusionFPDim_iso k ((Mon.forget C).mapIso i.symm)).trans (fusionFPDim_unit k)
  apply (t.iff_dimension_eq (IsDominant.of_essSurj (𝟭 C))).mpr
  simpa only [eq,div_one] using t.dominant.fusionGlobalFPDim_div_induced k a

end IsWeaklyTerminalBraidedQuotient

namespace IsDominant

/-- To test weak terminality, it suffices to test the kernel on connected
transparent étale algebras of the source. -/
theorem weaklyTerminal_iff_connectedEtale (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔
      ∀ (A : C) [MonObj A], IsConnectedEtaleAlgebraObject k A →
        (∀ X, Centralizes X A) → tensorKernel Q A := by
  refine ⟨fun h _ _ et tr => h.etale_kernel et.1 tr,?_⟩
  intro h
  let := TensorCategory.small_field k C
  obtain ⟨P,cat,fus,⟨N⟩⟩ := BraidedFusionCategory.exists_model_with_homs.{v} k D
  let F := Q ⋙ N.equiv.functor
  have df : IsDominant F := d.comp_equivalence_iso (G := N.equiv.functor) (Iso.refl _)
  refine IsWeaklyTerminalBraidedQuotient.of_comparison (F := F) ?_ N
    (MonoidallyIsomorphic.refl F)
  apply df.weaklyTerminal_iff_identity.mpr
  apply IsWeaklyTerminalBraidedQuotient.of_trivial_transparent
  intro A m et tr
  let := SimpleClass.fintype k C
  obtain ⟨R,⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k F
  let := a.rightAdjointLaxMonoidal
  have u : IsSumOfTensorUnits (Q.obj (R.obj A)) :=
    h (R.mapMon.obj (Mon.mk A)).X (et.rightAdjoint a)
      (fun X => centralizes_rightAdjoint a X A (tr _))
  let := FusionCategory.projective k A
  let := injective_of_projective A
  have := df.epi_counit a A
  exact et.trivial_of_isSumOfTensorUnits ((u.map N.equiv.functor).quotient k (a.counit.app A))

/-- The same criterion with arbitrary transparent étale algebras. -/
theorem weaklyTerminal_iff_etale (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔
      ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A →
        (∀ X, Centralizes X A) → tensorKernel Q A :=
  ⟨fun h _ _ et tr => h.etale_kernel et tr,
    fun h => d.weaklyTerminal_iff_connectedEtale.mpr (fun A _ et tr => h A et.1 tr)⟩

/-- A dominant braided functor is weakly terminal exactly when the Müger
center of its target is completely anisotropic. -/
theorem weaklyTerminal_iff_mugerCenter [Fintype (SimpleClass D)] (d : IsDominant Q) :
    IsWeaklyTerminalBraidedQuotient k Q ↔
      letI := BraidedFusionCategory.ofExisting k D
      IsCompletelyAnisotropic k (⊤ : ClosedSimpleClasses k D).centralizer.Category := by
  let := BraidedFusionCategory.ofExisting k D
  let Z := (⊤ : ClosedSimpleClasses k D).centralizer
  have mem (A : D) : Z.property A ↔ ∀ X, Centralizes X A := by
    unfold Z
    rw [centralizer,centralizerClasses_property,property_top]
    exact ⟨fun h X => (h X trivial).symm, fun h X _ => (h X).symm⟩
  rw [d.weaklyTerminal_iff_identity]
  constructor
  · intro h A m et
    apply et.trivial_of_isSumOfTensorUnits
    apply (isSumOfTensorUnits_map_iff Z.property.ι Z.property.fullyFaithfulι A).mp
    let := Z.property.ι.monObjObj A
    exact h.etale_kernel (A := Z.property.ι.obj A) (et.1.map Z.property.ι)
      ((mem A.obj).mp A.property)
  · intro h
    apply IsWeaklyTerminalBraidedQuotient.of_trivial_transparent
    intro A m et tr
    have z := (mem A).mpr tr
    let := restrictMonObj Z.property z
    have hz := Z.restrictEtaleAlgebra et.1 z
    exact et.trivial_of_isSumOfTensorUnits ((h.isSumOfTensorUnits hz).map Z.property.ι)

end IsDominant

end CatLib
