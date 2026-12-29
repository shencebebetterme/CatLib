/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:51:25 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.ParameterClasses
public import CatLib.FusionCategory.Grothendieck.ForgetRealization

/-! # Realizing a numbered Tambara–Yamagami table

The catalog can order the label set arbitrarily. All three constructions
use CatLib's graded-vector-space tensor model and its original basis
identification in the Grothendieck ring. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- A table in the catalog identified with a Tambara–Yamagami rule. -/
structure CatalogRow (A : Type) [AddCommGroup A] [DecidableEq A]
    {n : ℕ} {t : FusionTable n} {u d} (_ : t.Laws u d) where
  labels : Fin n ≃ Label A
  table_eq : t = table labels

namespace CatalogRow

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d} (R : CatalogRow A h)

/-- Read the original group labels on any categorification of this row. -/
def numbering (P : Realization ℂ h) : Label A ≃ SimpleClass P.C := R.labels.symm.trans P.labels

omit [Fintype A] in
theorem multiplicity (P : Realization ℂ h) (a b c : Label A) :
    fusionMultiplicity ℂ (R.numbering P a).rep (R.numbering P b).rep (R.numbering P c).rep =
      fusion a b c := by
  change categoryTable ℂ P.labels (R.labels.symm a) (R.labels.symm b) (R.labels.symm c) = _
  rw [P.table_eq.trans R.table_eq]
  simp [table]

def basis (P : Realization ℂ h) : NormalBasis A P.C :=
  (NormalBasis.of_labels (R.numbering P) (R.multiplicity P)).choose

theorem objects (P : Realization ℂ h) (a : Label A) :
    (R.basis P).basis.X a = (R.numbering P a).rep :=
  congrFun (NormalBasis.of_labels (R.numbering P) (R.multiplicity P)).choose_spec a

/-- A concrete tensor category for every pair of parameters. -/
def tensorModel (x : TensorData A) : Realization.{1,0} ℂ h :=
  Realization.ofTable ℂ h (Category x.χ x.τ) ((recoupling x.χ x.τ).numbering R.labels)
    ((categoryTable_eq x.χ x.τ R.labels).trans R.table_eq.symm)

/-- A concrete braided category realizing a set of exchange parameters. -/
def braidedModel (x : BraidedData A) : BraidedRealization.{1,0} ℂ h where
  toRealization := R.tensorModel x.toTensorData
  braiding := (NormalBasis.standard x.χ x.τ).braidingEquiv.symm x.exchange

/-- The standard line basis on the braided model. -/
abbrev modelBasis (x : BraidedData A) : NormalBasis A (R.braidedModel x).C :=
  NormalBasis.standard x.χ x.τ

theorem model_parameter (x : BraidedData A) : (R.modelBasis x).parameter = x.exchange :=
  (NormalBasis.standard x.χ x.τ).braidingEquiv.apply_symm_apply x.exchange

/-- A concrete ribbon for either sign on this braided category. -/
def ribbonModel (x : BraidedData A) (s : TwistSign) : RibbonRealization.{1,0} ℂ h where
  toBraidedRealization := R.braidedModel x
  ribbon := (R.modelBasis x).ribbonEquiv.symm s

theorem model_sign (x : BraidedData A) (s : TwistSign) :
    (R.modelBasis x).ribbonEquiv (R.ribbonModel x s).ribbon = s :=
  (R.modelBasis x).ribbonEquiv.apply_symm_apply s

include R in
theorem card_braidings (P : Realization ℂ h) :
    Nat.card (BraidedCategory P.C) = if ∀ a : A, a+a=0 then Fintype.card A * 2 else 0 :=
  TambaraYamagami.card_braidings (R.numbering P) (R.multiplicity P)

include R in
theorem card_ribbonChoices (P : Realization ℂ h) :
    Nat.card (RibbonChoices P.C) = if ∀ a : A, a+a=0 then Fintype.card A * 4 else 0 :=
  TambaraYamagami.card_ribbonChoices (R.numbering P) (R.multiplicity P)

include R in
theorem no_braiding (a : A) (ha : a+a ≠ 0) (P : Realization ℂ h) :
    IsEmpty (BraidedCategory P.C) :=
  not_nonempty_iff.mp fun b => ha ((R.basis P).braidable_iff.mp b a)

include R in
theorem no_braided (a : A) (ha : a+a ≠ 0) : IsEmpty (BraidedRealization ℂ h) :=
  ⟨fun P => (R.no_braiding a ha P.toRealization).false P.braiding⟩

include R in
theorem no_ribbon (a : A) (ha : a+a ≠ 0) : IsEmpty (RibbonRealization ℂ h) :=
  ⟨fun P => (R.no_braided a ha).false P.toBraidedRealization⟩

end CatalogRow
end CatLib.TambaraYamagami
