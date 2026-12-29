/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:52:54 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.CatalogRow
public import CatLib.Classification.Invariant

/-! # Actual tensor, braided and ribbon classes of a Tambara–Yamagami row

These quotients are by equivalences of categories. Every parameter orbit
has a model, and the parameter isometries characterize equivalence even
if the functor need not preserve the chosen identification of the ring. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.CatalogRow
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d} (R : CatalogRow A h)

abbrev TensorClass (h : t.Laws u d) := Quotient (Realization.tensorSetoid.{1,0} ℂ h)
abbrev BraidedClass (h : t.Laws u d) := Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ h)
abbrev RibbonClass (h : t.Laws u d) := Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ h)

def tensorInvariant (P : Realization ℂ h) : TensorData.Classes A :=
  (R.basis P).tensorData.orbit

def braidedInvariant (P : BraidedRealization ℂ h) : BraidedData.Classes A :=
  (R.basis P.toRealization).braidedData.orbit

def ribbonInvariant (P : RibbonRealization ℂ h) : BraidedData.Classes A × TwistSign :=
  (R.braidedInvariant P.toBraidedRealization,(R.basis P.toRealization).ribbonEquiv P.ribbon)

theorem tensorInvariant_eq (P : Realization ℂ h) (Q : NormalBasis A P.C) :
    R.tensorInvariant P = Q.tensorData.orbit :=
  (TensorData.orbit_eq_iff _ _).mpr (((R.basis P).tensor_iff Q).mp
    ((Realization.tensorSetoid_iff P P).mp ((Realization.tensorSetoid ℂ h).refl P)))

theorem braidedInvariant_eq (P : BraidedRealization ℂ h) (Q : NormalBasis A P.C) :
    R.braidedInvariant P = Q.braidedData.orbit :=
  (BraidedData.orbit_eq_iff _ _).mpr (((R.basis P.toRealization).braided_iff Q).mp
    ((BraidedRealization.braidedSetoid ℂ h).refl P))

theorem sign_eq (P : RibbonRealization ℂ h) (Q : NormalBasis A P.C) :
    (R.ribbonInvariant P).2 = Q.ribbonEquiv P.ribbon :=
  (((R.basis P.toRealization).ribbon_iff Q P.ribbon P.ribbon).mp
    ((RibbonRealization.ribbonSetoid ℂ h).refl P)).2

@[simp] theorem tensorInvariant_model (x : TensorData A) :
    R.tensorInvariant (R.tensorModel x) = x.orbit :=
  R.tensorInvariant_eq (R.tensorModel x) (NormalBasis.standard x.χ x.τ)

@[simp] theorem braidedInvariant_model (x : BraidedData A) :
    R.braidedInvariant (R.braidedModel x) = x.orbit := by
  rw [R.braidedInvariant_eq _ (R.modelBasis x)]
  unfold NormalBasis.braidedData
  rw [R.model_parameter]
  rfl

@[simp] theorem ribbonInvariant_model (x : BraidedData A) (s : TwistSign) :
    R.ribbonInvariant (R.ribbonModel x s) = (x.orbit,s) :=
  Prod.ext (R.braidedInvariant_model x)
    ((R.sign_eq (R.ribbonModel x s) (R.modelBasis x)).trans (R.model_sign x s))

/-- The invariants compare arbitrary universes with each other, in
particular with the standard models. -/
theorem tensor_iff (P : Realization ℂ h) (Q : Realization ℂ h) :
    TensorCategory.IsTensorEquivalent ℂ P.C Q.C ↔ R.tensorInvariant P = R.tensorInvariant Q := by
  rw [tensorInvariant,tensorInvariant,TensorData.orbit_eq_iff]
  exact (R.basis P).tensor_iff (R.basis Q)

theorem braided_iff (P : BraidedRealization ℂ h) (Q : BraidedRealization ℂ h) :
    TensorCategory.IsBraidedEquivalent ℂ P.C Q.C ↔ R.braidedInvariant P = R.braidedInvariant Q := by
  rw [TensorCategory.isBraidedEquivalent_iff_nonempty,braidedInvariant,braidedInvariant,
    BraidedData.orbit_eq_iff]
  exact (R.basis P.toRealization).braided_iff (R.basis Q.toRealization)

theorem ribbon_iff (P : RibbonRealization ℂ h) (Q : RibbonRealization ℂ h) :
    TensorCategory.IsRibbonEquivalent ℂ P.ribbon.θ Q.ribbon.θ ↔
      R.ribbonInvariant P = R.ribbonInvariant Q := by
  rw [← RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ P.ribbon Q.ribbon]
  simp only [ribbonInvariant,Prod.mk.injEq,braidedInvariant,BraidedData.orbit_eq_iff]
  exact (R.basis P.toRealization).ribbon_iff (R.basis Q.toRealization) P.ribbon Q.ribbon

/-- A parametrization by pair isometry classes gives actual tensor
representatives without any restriction on the input universes. -/
theorem existsUnique_tensor {I : Type*} (P : Realization ℂ h)
    (f : I → TensorData A) (b : Function.Bijective (fun i => (f i).orbit)) :
    ∃! i, TensorCategory.IsTensorEquivalent ℂ P.C (R.tensorModel (f i)).C := by
  apply (existsUnique_congr (fun i => ?_)).mpr (b.existsUnique (R.tensorInvariant P))
  rw [R.tensor_iff,R.tensorInvariant_model,eq_comm]

theorem existsUnique_braided {I : Type*} (P : BraidedRealization ℂ h)
    (f : I → BraidedData A) (b : Function.Bijective (fun i => (f i).orbit)) :
    ∃! i, TensorCategory.IsBraidedEquivalent ℂ P.C (R.braidedModel (f i)).C := by
  apply (existsUnique_congr (fun i => ?_)).mpr (b.existsUnique (R.braidedInvariant P))
  rw [R.braided_iff,R.braidedInvariant_model,eq_comm]

theorem existsUnique_ribbon {I : Type*} (P : RibbonRealization ℂ h)
    (f : I → BraidedData A) (b : Function.Bijective (fun i => (f i).orbit)) :
    ∃! p : I × TwistSign, TensorCategory.IsRibbonEquivalent ℂ P.ribbon.θ
      (R.ribbonModel (f p.1) p.2).ribbon.θ := by
  let e := Equiv.prodCongr (Equiv.ofBijective _ b) (Equiv.refl TwistSign)
  apply (existsUnique_congr (fun p => ?_)).mpr (e.bijective.existsUnique (R.ribbonInvariant P))
  rw [R.ribbon_iff,R.ribbonInvariant_model,eq_comm]
  rfl

theorem tensor_classification :
    ClassifiedBy (Realization.tensorSetoid.{1,0} ℂ h) R.tensorInvariant (fun _ => True) where
  exists_iff x := by
    induction x using Quotient.inductionOn with
    | _ P => exact ⟨fun _ => ⟨R.tensorModel P,R.tensorInvariant_model P⟩,fun _ => trivial⟩
  equiv_iff P Q := by
    rw [Realization.tensorSetoid_iff,R.tensor_iff]

theorem braided_classification :
    ClassifiedBy (BraidedRealization.braidedSetoid.{1,0} ℂ h) R.braidedInvariant
      (fun _ => True) where
  exists_iff x := by
    induction x using Quotient.inductionOn with
    | _ P => exact ⟨fun _ => ⟨R.braidedModel P,R.braidedInvariant_model P⟩,fun _ => trivial⟩
  equiv_iff P Q := by
    rw [BraidedRealization.braidedSetoid_iff,R.braided_iff]

theorem ribbon_classification :
    ClassifiedBy (RibbonRealization.ribbonSetoid.{1,0} ℂ h) R.ribbonInvariant
      (fun _ => True) where
  exists_iff x := by
    obtain ⟨x,s⟩ := x
    induction x using Quotient.inductionOn with
    | _ P => exact ⟨fun _ => ⟨R.ribbonModel P s,R.ribbonInvariant_model P s⟩,fun _ => trivial⟩
  equiv_iff P Q := by
    rw [RibbonRealization.ribbonSetoid_iff,R.ribbon_iff]

def tensorClasses : TensorClass h ≃ TensorData.Classes A :=
  R.tensor_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

def braidedClasses : BraidedClass h ≃ BraidedData.Classes A :=
  R.braided_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

def ribbonClasses : RibbonClass h ≃ BraidedData.Classes A × TwistSign :=
  R.ribbon_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

end CatLib.TambaraYamagami.CatalogRow
