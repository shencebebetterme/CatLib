/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:46:59 +08:00
-/
module

public import CatLib.FusionCategory.Morita.EndAlgebra
public import CatLib.FusionCategory.Dimension.InternalHom
public import CatLib.FusionCategory.Center.HaploidRepresentative
public import CatLib.TensorCategory.Module.TraceForm.Radical
public import CatLib.TensorCategory.Module.TraceForm.SimpleModule

/-! # Nondegenerate Morita representatives

Kong–Runkel, Proposition 4.10, using the internal end of a right module.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory Limits MonoidalCategory ModuleInternalHom FusionCenter FrobeniusPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (p : PivotalStructure C)
  (A : Mon C) [Simple ((toActionModules A A).obj (Bimod.regular A))]

omit [Simple ((toActionModules A A).obj (Bimod.regular A))] in
private theorem dim_iff (X : C) : pivotalDimension ℂ p X ≠ 0 ↔ (p.dim X).asHom ≠ 0 := by
  unfold pivotalDimension
  rw [map_ne_zero_iff _ (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm.injective]
  exact ⟨fun h z => h (End.ext z),fun h z => h (congrArg End.asHom z)⟩

/-- The internal end of every module of nonzero spherical dimension is a
simple nondegenerate Morita representative. Simplicity of the original
algebra suffices. -/
theorem nondegenerate_end (sp : p.IsSpherical) (J : RightModules A.X)
    (nz : (p.dim J.A).asHom ≠ 0) {H : RightModules A.X → C}
    (h : ∀ Y, ModuleInternalHom C J Y (H Y)) :
    let B := endAlgebra (h J)
    Simple ((toActionModules B B).obj (Bimod.regular B)) ∧
      Nondegenerate p B.X ∧ AlgebraMoritaEquivalent A B := by
  let B := endAlgebra (h J)
  let := RightModules.finiteAbelian ℂ A
  let := RightModules.linearModuleCategory ℂ A.X
  obtain ⟨⟨i⟩,ss,irr⟩ := simple_modules A
  have n : ¬ IsZero J := by
    intro z
    have w : 𝟙 J.A = 0 := congrArg Monad.Algebra.Hom.f (z.eq_of_src (𝟙 J) 0)
    apply nz
    rw [← p.leftTrace_id,w]
    simp [PivotalStructure.leftTrace,pivotalEndTrace,leftQuantumTrace]
  let E := reconstructionFromNonzero ss irr n h
  let : Nonempty (SimpleClass (RightModules B.X)) :=
    ⟨@SimpleClass.of _ _ _ (E.toFunctor.obj i.rep) (simple_obj E.toFunctor _)⟩
  let : Simple ((toActionModules B B).obj (Bimod.regular B)) :=
    simple_of_modules ℂ B (RightModules.semisimple_of_fusion ℂ (separable_endAlgebra ℂ h ss))
      (E.inverse.indecomposable_of_equivalence ss irr)
  refine ⟨inferInstance, nondegenerate_of_dimension ℂ p B ?_,
    (algebraMoritaEquivalent_iff _ _).mpr ⟨E⟩⟩
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (RightModules A.X)
  apply (dim_iff p B.X).mp
  exact Spherical.end_ne_zero ss h p sp (rightModuleMonad A.X).forget
    (fun _ _ => ⟨Iso.refl _⟩) ((dim_iff p J.A).mpr nz)

/-- Kong–Runkel, Proposition 4.10(ii). -/
theorem nondegenerate_representative (sp : p.IsSpherical) (nd : Nondegenerate p A.X) :
    ∃ B : Mon C, Nondegenerate p B.X ∧ Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧
      Simple ((toActionModules B B).obj (Bimod.regular B)) ∧ AlgebraMoritaEquivalent A B := by
  obtain ⟨⟨i⟩,_⟩ := simple_modules A
  let := RightModules.linearModuleCategory ℂ A.X
  choose H a using fun Y => exists_rep (C := C) ℂ i.rep Y
  let h (Y) := (a Y).some
  obtain ⟨s,d,m⟩ := nondegenerate_end p A sp i.rep (module_dimension ℂ p nd i.rep) h
  exact ⟨endAlgebra (h i.rep),d,CanonicalAlgebra.connected_internalEnd ℂ (h i.rep),s,m⟩

end CatLib.Bimodule
