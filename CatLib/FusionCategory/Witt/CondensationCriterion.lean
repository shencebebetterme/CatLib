/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:14:38 +08:00
-/
module

public import CatLib.FusionCategory.CondensationTransport
public import CatLib.FusionCategory.EtaleTransport
public import CatLib.FusionCategory.MaximalCondensation
public import CatLib.FusionCategory.Witt.SurfaceModels
public import CatLib.TwoCategory.MaximalAlgebra

/-! # Comparing Witt classes by a single condensation

For either category choose any maximal connected étale algebra. Equality
means that their two local module categories are braided equivalent.
Additive inversion requires reversing exactly one of the two braidings.
The inputs and the local module categories need not lie in a common
object or morphism universe.
-/

@[expose] public section
noncomputable section
namespace CatLib.NondegenerateBraidedFusion
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X Y : NondegenerateBraidedFusion k)

@[simp] theorem wittClass_reverse : X.reverse.wittClass = -X.wittClass := by
  obtain ⟨M,⟨E⟩⟩ := X.exists_wittModel
  rw [X.wittClass_eq (M := M) E, X.reverse.wittClass_eq (M := M.reverse) E.reverse,
    Witt.reverse_class]

/-- The actual category of local modules, in its original universes. -/
def localModel {A : X.C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    NondegenerateBraidedFusion k := by
  let := LocalModules.braidedFusion k A ha
  exact ⟨LocalModules A, LocalModules.nondegenerate k A ha X.nd⟩

/-- Computing a Witt class commutes with condensation without resizing the
specified algebra or assuming that its local modules are small. -/
theorem wittClass_localModel {A : X.C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) :
    (X.localModel ha).wittClass = X.wittClass := by
  obtain ⟨M,⟨E⟩⟩ := X.exists_wittModel
  have hb := ha.map E.symm.equiv.functor E.symm.equiv.fullyFaithfulFunctor
  let := ha.1.1
  let := hb.1.1
  obtain ⟨F⟩ := E.symm.localModules_of_class_eq ha hb (E.symm.condensableClasses_of ha)
  rw [X.wittClass_eq (M := M) E, Witt.condensation M _ hb]
  exact (X.localModel ha).wittClass_eq (M := M.condense _ hb) F.symm

theorem wittClass_eq_iff_braided (x : IsCompletelyAnisotropic k X.C)
    (y : IsCompletelyAnisotropic k Y.C) :
    X.wittClass = Y.wittClass ↔ Nonempty (LinearBraidedEquivalence k X.C Y.C) := by
  refine ⟨fun h => ?_,fun ⟨E⟩ => X.wittClass_congr (Y := Y) E⟩
  obtain ⟨M,⟨E⟩⟩ := X.exists_wittModel
  obtain ⟨N,⟨F⟩⟩ := Y.exists_wittModel
  rw [X.wittClass_eq (M := M) E,Y.wittClass_eq (M := N) F] at h
  obtain ⟨e⟩ := Witt.anisotropic_unique h
    (E.completelyAnisotropic_iff.mpr x) (F.completelyAnisotropic_iff.mpr y)
  exact ⟨E.symm.trans (e.trans F)⟩

theorem wittClass_eq_neg_iff_braided (x : IsCompletelyAnisotropic k X.C)
    (y : IsCompletelyAnisotropic k Y.C) :
    X.wittClass = -Y.wittClass ↔ Nonempty (LinearBraidedEquivalence k X.C Y.reverse.C) := by
  rw [← Y.wittClass_reverse]
  exact X.wittClass_eq_iff_braided Y.reverse x y.reverse

variable {A : X.C} [MonObj A] {B : Y.C} [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)
    (ma : IsMax (of ha)) (mb : IsMax (of hb))

/-- Maximality in the order by algebra embeddings is sufficient. -/
theorem localModel_anisotropic (h : IsMax (of ha)) : IsCompletelyAnisotropic k (X.localModel ha).C :=
  (LocalModules.anisotropic_iff_maximal k A ha).mpr h

omit [CharZero k] in
/-- Existence follows from the largest-dimension étale algebra. -/
theorem exists_maximal :
    ∃ (A : X.C) (_ : MonObj A) (h : IsConnectedEtaleAlgebraObject k A), IsMax (of h) := by
  let := AdmitsFusion.ofExisting k X.C
  obtain ⟨V,m,h,bound⟩ := TwoCategory.exists_isCondensable_maximal k (C := X.C)
  refine ⟨V,m,h,fun b => ?_⟩
  refine Quotient.inductionOn b ?_
  intro W le
  by_contra not_le
  exact (strictMono_fpDim (lt_of_le_not_ge le not_le)).not_ge (bound W.obj.X W.property)

include ma mb

theorem wittClass_eq_iff_local :
    X.wittClass = Y.wittClass ↔
      Nonempty (LinearBraidedEquivalence k (X.localModel ha).C (Y.localModel hb).C) := by
  rw [← X.wittClass_localModel ha, ← Y.wittClass_localModel hb]
  exact wittClass_eq_iff_braided _ _ (X.localModel_anisotropic ha ma) (Y.localModel_anisotropic hb mb)

theorem wittClass_eq_neg_iff_local :
    X.wittClass = -Y.wittClass ↔
      Nonempty (LinearBraidedEquivalence k (X.localModel ha).C (Y.localModel hb).reverse.C) := by
  rw [← X.wittClass_localModel ha, ← Y.wittClass_localModel hb]
  exact wittClass_eq_neg_iff_braided _ _ (X.localModel_anisotropic ha ma)
    (Y.localModel_anisotropic hb mb)

omit ma mb

/-- In particular no iterated chain is needed. Each category admits an
actual single condensation to a common completely anisotropic category. -/
theorem wittClass_eq_iff_direct :
    X.wittClass = Y.wittClass ↔
      ∃ (A : X.C) (_ : MonObj A) (h : IsConnectedEtaleAlgebraObject k A)
        (B : Y.C) (_ : MonObj B) (g : IsConnectedEtaleAlgebraObject k B),
        IsMax (of h) ∧ IsMax (of g) ∧
          Nonempty (LinearBraidedEquivalence k (X.localModel h).C (Y.localModel g).C) := by
  constructor
  · intro eq
    obtain ⟨U,u,h,m⟩ := X.exists_maximal
    obtain ⟨V,v,g,n⟩ := Y.exists_maximal
    exact ⟨U,u,h,V,v,g,m,n,(X.wittClass_eq_iff_local Y h g m n).mp eq⟩
  · rintro ⟨U,u,h,V,v,g,m,n,e⟩
    exact (X.wittClass_eq_iff_local Y h g m n).mpr e

end CatLib.NondegenerateBraidedFusion
