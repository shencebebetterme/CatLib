/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:23:01 +08:00
-/
module

public import CatLib.Classification.Modular.DataClasses
public import CatLib.Modular.MatrixGalois

/-! # Equivariance of the low-rank realization bijection

A single field automorphism conjugates the entire pair of matrices.
An equivalence can use any simultaneous relabeling preserving the
vacuum. The orbit relation and its sizes do not depend on the object
universe of the categorical representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
universe u v

variable {X Y : Type*} {a : (ℂ ≃+* ℂ) → X → X} {b : (ℂ ≃+* ℂ) → Y → Y}

theorem GaloisRelated.of_equivariant (e : X ≃ Y)
    (act : ∀ σ x, e (a σ x) = b σ (e x)) (x y : X) :
    GaloisRelated a x y ↔ GaloisRelated b (e x) (e y) := by
  apply exists_congr
  intro σ
  rw [← act,e.injective.eq_iff]

theorem GaloisRelated.single (a : (ℂ ≃+* ℂ) → X → X) (c : Nat.card X = 1) :
    OrbitSizes (GaloisRelated a) {1} := by
  let := (Nat.card_eq_one_iff_unique.mp c).1
  exact OrbitSizes.single (fun _ _ => ⟨RingEquiv.refl _,Subsingleton.elim _ _⟩) c (by decide)

namespace ModularRankModel
variable {n : ℕ}

theorem resize_conjugate (P : ModularRankModel.{u} n) (σ : ℂ ≃+* ℂ) :
    (resize.{v} (P.conjugate σ)).twist.EquivalentOver ℂ
      ((resize.{v} P).conjugate σ).twist := by
  have h : ((resize.{v} P).conjugate σ).twist.EquivalentOver ℂ (P.conjugate σ).twist :=
    (resize_equivalent.{v} P).conjugateScalars σ
  exact (resize_equivalent.{v} (P.conjugate σ)).trans h.symm

theorem classesResize_onRibbon (σ : ℂ ≃+* ℂ) (x : Classes.{u} n) :
    classesResize.{u,v} n (onRibbon σ x) = onRibbon σ (classesResize.{u,v} n x) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  exact Quotient.sound (resize_conjugate.{u,v} P σ)

theorem classesResize_onBraided (σ : ℂ ≃+* ℂ) (x : BraidedClasses.{u} n) :
    braidedClassesResize.{u,v} n (onBraided σ x) =
      onBraided σ (braidedClassesResize.{u,v} n x) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  exact Quotient.sound (resize_conjugate.{u,v} P σ).nonempty

theorem ribbon_orbit_resize (x y : Classes.{u} n) :
    RibbonOrbit n x y ↔ RibbonOrbit n (classesResize.{u,v} n x) (classesResize.{u,v} n y) :=
  GaloisRelated.of_equivariant _ classesResize_onRibbon x y

theorem braided_orbit_resize (x y : BraidedClasses.{u} n) :
    BraidedOrbit n x y ↔ BraidedOrbit n (braidedClassesResize.{u,v} n x)
      (braidedClassesResize.{u,v} n y) :=
  GaloisRelated.of_equivariant _ classesResize_onBraided x y

theorem matrixClassesEquiv_onRibbon (h : n ≤ 5) (σ : ℂ ≃+* ℂ) (x : Classes.{u} n) :
    matrixClassesEquiv h (onRibbon σ x) =
      RealizedMatrices.onClasses σ (matrixClassesEquiv h x) :=
  (congrArg matrixClass (classesResize_onRibbon.{u,1} σ x)).trans (matrixClass_onRibbon σ _)

theorem matrixClassesEquiv_orbit (h : n ≤ 5) (x y : Classes.{u} n) :
    RibbonOrbit n x y ↔ RealizedMatrices.GaloisOrbit n
      (matrixClassesEquiv h x) (matrixClassesEquiv h y) :=
  GaloisRelated.of_equivariant _ (matrixClassesEquiv_onRibbon h) x y

theorem matrix_orbit_sizes (h : n ≤ 5) {w : Multiset ℕ} (p : OrbitSizes (RibbonOrbit.{u} n) w) :
    OrbitSizes (RealizedMatrices.GaloisOrbit n) w := by
  apply OrbitSizes.congr (matrixClassesEquiv.{u} h).symm _ p
  intro x y
  rw [matrixClassesEquiv_orbit h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem one_orbits : OrbitSizes (BraidedOrbit.{u} 1) {1} ∧ OrbitSizes (RibbonOrbit.{u} 1) {1} := by
  have c := (card_matrixClasses.{u} (by decide : 1 ≤ 5)).symm.trans RealizedMatrices.card_rank_one
  refine ⟨GaloisRelated.single _ ?_,GaloisRelated.single _ c⟩
  obtain ⟨ss,⟨q⟩⟩ := Nat.card_eq_one_iff_unique.mp c
  let f : Classes.{u} 1 → BraidedClasses.{u} 1 := Quotient.map id fun _ _ ⟨E,_⟩ => ⟨E⟩
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨f q⟩⟩
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ P Q => exact congrArg f (ss.elim (Quotient.mk _ P) (Quotient.mk _ Q))

end ModularRankModel
end CatLib
