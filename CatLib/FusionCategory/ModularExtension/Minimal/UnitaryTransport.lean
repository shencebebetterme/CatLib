/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:36:19 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryClasses
public import CatLib.FusionCategory.ModularExtension.Minimal.BaseChange
public import CatLib.FusionCategory.Grothendieck.UnitaryResize
public import CatLib.FusionCategory.Unitarity.DaggerPresentation
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse

/-! # Changing the base and universes of a unitary modular extension

A braided equivalence of bases need not respect a dagger. Precomposition is nevertheless
defined on marked unitary extension classes, since only the target must be unitary.
We replace this target by a unitary model in the universes of the new base.
-/

@[expose] public section
noncomputable section

namespace CatLib.TensorCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

universe u v u' v'

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D]

/-- Resize the unitary fusion datum and pull its braiding back along the
unitary tensor equivalence. The comparison respects the original dagger. -/
theorem IsUnitaryFusion.exists_braided_model [AdmitsFusion ℂ D] [DaggerCategory D]
    [DaggerLinear D] [IsUnitaryFusion D] :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : UFC P) (_ : BraidedCategory P)
      (e : LinearBraidedEquivalence ℂ P D), IsUnitaryMonoidalEquivalence e.equiv.functor := by
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := D)).some
  let := AdmitsFusion.withDuals ℂ D
  let := IsUnitaryFusion.admitsCStarNorm D
  let := AdmitsCStarNorm.toCStarCategory D
  let := UnitaryFusionCategory.ofExisting D
  obtain ⟨P,c,f,e,m,h⟩ := UnitaryFusionCategory.exists_model_in_universes.{u,v} D
  let := h.1
  let := h.2.1
  let := BraidedCategory.ofFullyFaithful e.functor
  let : e.functor.Braided := braidedOfFullyFaithful e.functor
  exact ⟨P,c,f,inferInstance,{ equiv := e },h⟩

/-- A model in arbitrary universes with positive monoidal dagger and unitary braiding. -/
theorem IsUnitaryBraidedFusion.exists_model [AdmitsFusion ℂ D] [DaggerCategory D]
    [DaggerLinear D] [IsUnitaryFusion D] :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : BraidedFusionCategory ℂ P)
      (_ : CStarCategory P) (_ : UnitaryMonoidalCategory P),
      Nonempty (LinearBraidedEquivalence ℂ D P) := by
  obtain ⟨P,c,f,b,e,_⟩ := IsUnitaryFusion.exists_braided_model.{u,v} (D := D)
  exact ⟨P,c,BraidedFusionCategory.ofExisting ℂ P,inferInstance,inferInstance,⟨e.symm⟩⟩

/-- A unitary minimal extension, presented using the same universes as the base. -/
def ModularExtension.ofUnitary {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]
    [CStarCategory C] [UnitaryMonoidalCategory C] (i : B ⥤ C) [i.Braided]
    (h : IsMinimalExtension i) : ModularExtension B := by
  let := UnitaryFusionCategory.ofExisting C
  let := h.isFusion
  let := IsUnitaryBraidedFusion.ofExisting C
  let : IsUnitaryModular C := ⟨h.hasTrivialMugerCenter⟩
  exact { carrier := C, ι := i, isMinimalExtension := h }

/-- Replace the target by a unitary model in the universes of the new base. -/
theorem ModularExtension.exists_precomp (e : LinearBraidedEquivalence ℂ D B)
    (U : ModularExtension B) :
    ∃ V : ModularExtension D, LinearBraidedEquivalence.Over ℂ (e.equiv.functor ⋙ U.ι) V.ι := by
  let := U.isFusion
  let := U.daggerCategory
  let := U.daggerLinear
  let := U.isUnitaryModular
  obtain ⟨P, _, _, _, _, ⟨F⟩⟩ :=
    IsUnitaryBraidedFusion.exists_model.{u',v'} (D := U.carrier)
  have h := U.isMinimalExtension.precomp_equivalence e.equiv.functor
  exact ⟨.ofUnitary _ (h.comp_equivalence F.equiv.functor),
    LinearBraidedEquivalence.Over.comp_equivalence _ _⟩

namespace Mext

/-- Pull back marked classes along a braided equivalence of bases. -/
def precomp (e : LinearBraidedEquivalence ℂ D B) : Mext B → Mext D :=
  Quotient.map (fun U => (U.exists_precomp e).choose) (by
    intro U V h
    apply Quotient.exact
    apply mk_eq_iff.mpr
    have h' := mk_eq_iff.mp (Quotient.sound h)
    exact (U.exists_precomp e).choose_spec.symm.trans
      ((h'.precomp e.equiv.functor).trans (V.exists_precomp e).choose_spec))

/-- Forgetting the unitary structure commutes with changing the marked base. -/
@[simp] theorem forget_precomp (e : LinearBraidedEquivalence ℂ D B) (x : Mext B) :
    forget (precomp e x) = MinimalMext.precomp e (forget x) := by
  induction x using Quotient.ind with
  | _ U =>
    exact ((MinimalMext.precomp_apply_eq_iff e U.toMinimal
      (U.exists_precomp e).choose.toMinimal).mpr (U.exists_precomp e).choose_spec).symm

/-- The new class is uniquely determined by the composite marking. -/
theorem precomp_apply_eq_iff (e : LinearBraidedEquivalence ℂ D B)
    (U : ModularExtension B) (V : ModularExtension D) :
    precomp e U.cls = V.cls ↔ LinearBraidedEquivalence.Over ℂ (e.equiv.functor ⋙ U.ι) V.ι := by
  rw [← forget_injective.eq_iff,forget_precomp]
  exact MinimalMext.precomp_apply_eq_iff e U.toMinimal V.toMinimal

@[simp] theorem precomp_refl (x : Mext B) : precomp .refl x = x := by
  apply forget_injective
  rw [forget_precomp,MinimalMext.precomp_refl]

theorem precomp_congr (e f : LinearBraidedEquivalence ℂ D B)
    (a : e.equiv.functor ≅ f.equiv.functor) [a.hom.IsMonoidal] (x : Mext B) :
    precomp e x = precomp f x := by
  apply forget_injective
  rw [forget_precomp,forget_precomp,MinimalMext.precomp_congr e f a]

theorem precomp_trans {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] (e : LinearBraidedEquivalence ℂ D B)
    (f : LinearBraidedEquivalence ℂ C D) (x : Mext B) :
    precomp f (precomp e x) = precomp (f.trans e) x := by
  apply forget_injective
  rw [forget_precomp,forget_precomp,forget_precomp,MinimalMext.precomp_trans]

theorem precomp_inverse (e : LinearBraidedEquivalence ℂ D B)
    (f : LinearBraidedEquivalence ℂ B D) (u : f.equiv.functor ⋙ e.equiv.functor ≅ 𝟭 B)
    [u.hom.IsMonoidal] (x : Mext B) : precomp f (precomp e x) = x := by
  apply forget_injective
  rw [forget_precomp,forget_precomp,MinimalMext.precomp_inverse e f u]

/-- Pullback on unitary extension classes, with inverse given by the
quasi-inverse braided equivalence. -/
def precompEquiv (e : LinearBraidedEquivalence ℂ D B) : Mext B ≃ Mext D where
  toFun := precomp e
  invFun := precomp e.symm
  left_inv x := by
    apply forget_injective
    rw [forget_precomp,forget_precomp]
    exact (MinimalMext.precompEquiv e).symm_apply_apply _
  right_inv x := by
    apply forget_injective
    rw [forget_precomp,forget_precomp]
    exact (MinimalMext.precompEquiv e).apply_symm_apply _

end Mext
end CatLib.TensorCategory
