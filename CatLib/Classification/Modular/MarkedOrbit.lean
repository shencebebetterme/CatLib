/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:31:43 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisRows
public import CatLib.Classification.Modular.NondegenerateOrbit

/-! # Galois conjugation and changes of marking

The two operations commute. Galois equivalence after forgetting the
numbering of a modular category lifts to a single change of scalars
and a single permutation of the fusion table.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v w u' v'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
attribute [local instance] Abelian.hasFiniteBiproducts

namespace RibbonRealization

theorem conjugate_marked (P Q : RibbonRealization k h) (σ : k ≃+* k)
    (e : (markedSetoid k h).r P Q) :
    (markedSetoid k h).r (P.conjugate σ) (Q.conjugate σ) := by
  refine ⟨BraidedRealization.conjugate_marked _ _ σ e.1,fun i => ?_⟩
  exact (P.conjugate_twistScalar σ i).trans
    ((congrArg σ (e.2 i)).trans (Q.conjugate_twistScalar σ i).symm)

theorem conjugate_symm_marked (P : RibbonRealization k h) (σ : k ≃+* k) :
    (markedSetoid k h).r ((P.conjugate σ).conjugate σ.symm) P := by
  refine ⟨BraidedRealization.conjugate_symm_marked _ σ,fun i => ?_⟩
  exact ((P.conjugate σ).conjugate_twistScalar σ.symm i).trans
    ((congrArg σ.symm (P.conjugate_twistScalar σ i)).trans (σ.symm_apply_apply _))

def onMarkedRibbon (σ : k ≃+* k) : Equiv.Perm (Quotient (markedSetoid.{u,v,w} k h)) :=
  conjugateClasses (markedSetoid k h) conjugate conjugate_marked conjugate_symm_marked σ

theorem onMarkedRibbon_smul (σ : k ≃+* k) (g : t.automorphisms)
    (x : Quotient (markedSetoid k h)) :
    onMarkedRibbon σ (g • x) = g • onMarkedRibbon σ x := by
  obtain ⟨P⟩ := x
  rfl

theorem forgetMarkedRibbon_onMarkedRibbon (σ : k ≃+* k) (x : Quotient (markedSetoid k h)) :
    forgetMarkedRibbon k h (onMarkedRibbon σ x) =
      BraidedRealization.onMarkedBraided σ (forgetMarkedRibbon k h x) := by
  obtain ⟨P⟩ := x
  rfl

def onMarkedModular (σ : ℂ ≃+* ℂ) :
    Equiv.Perm (Quotient (modularMarkings.{u,v} ℂ h).marked) :=
  conjugateClasses (modularMarkings ℂ h).marked Modular.conjugate
    (fun P Q => conjugate_marked P.val Q.val) (fun P => conjugate_symm_marked P.val) σ

theorem onMarkedModular_smul (σ : ℂ ≃+* ℂ) (g : t.automorphisms)
    (x : Quotient (modularMarkings ℂ h).marked) :
    onMarkedModular σ (g • x) = g • onMarkedModular σ x := by
  obtain ⟨P⟩ := x
  rfl

theorem forget_onMarkedModular (σ : ℂ ≃+* ℂ) (x : Quotient (modularMarkings ℂ h).marked) :
    (modularMarkings ℂ h).forget (onMarkedModular σ x) =
      onRibbon σ ((modularMarkings ℂ h).forget x) := by
  obtain ⟨P⟩ := x
  rfl

theorem forgetMarkedModularRibbon_onMarkedModular (σ : ℂ ≃+* ℂ)
    (x : Quotient (modularMarkings ℂ h).marked) :
    forgetMarkedModularRibbon ℂ h (onMarkedModular σ x) =
      BraidedRealization.onMarkedNondegenerate σ (forgetMarkedModularRibbon ℂ h x) := by
  obtain ⟨P⟩ := x
  rfl

theorem forgetModularRibbon_forgetMarking (x : Quotient (modularMarkings ℂ h).marked) :
    forgetModularRibbon h ((modularMarkings ℂ h).forget x) =
      (BraidedRealization.nondegenerateMarkings ℂ h).forget (forgetMarkedModularRibbon ℂ h x) := by
  obtain ⟨P⟩ := x
  rfl

/-- The Galois orbit relation on the unnumbered quotient is the joint
orbit relation on marked classes. -/
theorem ribbonOrbit_forget_iff (x y : Quotient (modularMarkings.{u,v} ℂ h).marked) :
    RibbonOrbit h ((modularMarkings ℂ h).forget x) ((modularMarkings ℂ h).forget y) ↔
      ∃ (σ : ℂ ≃+* ℂ) (g : t.automorphisms), g • onMarkedModular σ y = x := by
  refine exists_congr fun σ => ?_
  rw [← forget_onMarkedModular,eq_comm]
  exact (modularMarkings ℂ h).projection.eq_iff _ _

theorem finite_marked_modular (h : t.Laws unit dual) :
    Finite (Quotient (modularMarkings.{u,v} ℂ h).marked) :=
  (modularMarkings ℂ h).projection.finite_iff.mpr (finite_modular h)

end RibbonRealization

namespace BraidedRealization

theorem finite_marked_nondegenerate (h : t.Laws unit dual) :
    Finite (Quotient (nondegenerateMarkings.{u,v} ℂ h).marked) :=
  (nondegenerateMarkings ℂ h).projection.finite_iff.mpr (finite_nondegenerate h)

end BraidedRealization
end CatLib.FusionTable
