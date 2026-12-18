/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:17:30 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Adjoints
public import CatLib.TensorCategory.FiniteTensor
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Dominance by embeddings, quotients and adjoint faithfulness -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace DominantBySubobjects

section
variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {L R : D ⥤ C}

theorem iff_unit (a : L ⊣ F) :
    DominantBySubobjects F ↔ ∀ Y, Mono (a.unit.app Y) := by
  refine ⟨fun h Y => ?_, fun h Y => ⟨_,_,h Y⟩⟩
  obtain ⟨X,i,m⟩ := h Y
  exact mono_of_mono_fac ((a.homEquiv Y X).apply_symm_apply i)

theorem iff_left (a : L ⊣ F) : DominantBySubobjects F ↔ L.Faithful := by
  rw [iff_unit a]
  exact ⟨fun _ => a.faithful_L_of_mono_unit_app, fun _ Y => inferInstance⟩

theorem iff_monad (a : L ⊣ F) [F.Faithful] :
    DominantBySubobjects F ↔ a.toMonad.toFunctor.Faithful := by
  rw [iff_left a]
  constructor
  · intro _
    exact inferInstanceAs (L ⋙ F).Faithful
  · intro h
    exact ⟨fun e => h.map_injective (congrArg F.map e)⟩

theorem quotients_iff (b : F ⊣ R) :
    (∀ Y, ∃ X, ∃ p : F.obj X ⟶ Y, Epi p) ↔ R.Faithful := by
  constructor
  · intro h
    let (Y : D) : Epi (b.counit.app Y) := by
      obtain ⟨X,p,m⟩ := h Y
      exact epi_of_epi_fac ((b.homEquiv X Y).symm_apply_apply p)
    exact b.faithful_R_of_epi_counit_app
  · intro _
    exact fun Y => ⟨_,b.counit.app Y,inferInstance⟩

end

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}

private theorem dual_epi {X Y : D} (i : X ⟶ Y) [m : Mono i] : Epi (rightAdjointMate i) := by
  have ex := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i) m
    (inferInstanceAs (Epi (cokernel.π i)))
  exact (rightDual_shortExact k _ ex).epi_g

private theorem dual_mono {X Y : D} (p : X ⟶ Y) [m : Epi p] : Mono (rightAdjointMate p) := by
  have ex := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
    (inferInstanceAs (Mono (kernel.ι p))) m
  exact (rightDual_shortExact k _ ex).mono_f

theorem iff_quotients [F.Monoidal] :
    DominantBySubobjects F ↔ ∀ Y, ∃ X, ∃ p : F.obj X ⟶ Y, Epi p := by
  constructor
  · intro h Y
    obtain ⟨X,i,m⟩ := h (ᘁY)
    let e := rightDualIso (mapExactPairing F X (Xᘁ)) (HasRightDual.exact (X := F.obj X))
    let u := rightDualIso ((RightRigidCategory.rightDual (ᘁY : D)).exact) (HasLeftDual.exact (Y := Y))
    let := dual_epi k i
    exact ⟨_,e.hom ≫ @rightAdjointMate D _ _ _ _ (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _) i ≫ u.hom,inferInstance⟩
  · intro h Y
    obtain ⟨X,p,m⟩ := h (ᘁY)
    let e := rightDualIso (mapExactPairing F X (Xᘁ)) (HasRightDual.exact (X := F.obj X))
    let u := rightDualIso ((RightRigidCategory.rightDual (ᘁY : D)).exact) (HasLeftDual.exact (Y := Y))
    let := dual_mono k p
    exact ⟨_,u.inv ≫ @rightAdjointMate D _ _ _ _ (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _) p ≫ e.inv,inferInstance⟩

theorem iff_right [F.Monoidal] {R : D ⥤ C} (b : F ⊣ R) :
    DominantBySubobjects F ↔ R.Faithful :=
  (iff_quotients k).trans (quotients_iff b)

/-- With enough projectives, every object is a quotient of a projective
which is also injective. This removes the subobject step in a subquotient. -/
theorem iff_dominant [F.Monoidal] [EnoughProjectives D] :
    DominantBySubobjects F ↔ IsDominant F := by
  refine ⟨dominant, fun h => (iff_quotients k).mpr fun Y => ?_⟩
  obtain ⟨X,A,i,p,m,e⟩ := h (Projective.over Y)
  let := injective_of_projective (Projective.over Y)
  let := epi_of_epi_fac (Injective.comp_factorThru p i)
  exact ⟨X,Injective.factorThru p i ≫ Projective.π Y,inferInstance⟩

end DominantBySubobjects
end CatLib
