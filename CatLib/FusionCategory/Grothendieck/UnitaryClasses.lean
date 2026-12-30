/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:15:58 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryResize
public import CatLib.FusionCategory.Unitarity.Reutter
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence
public import CatLib.FusionCategory.Grothendieck.PseudoUnitaryClasses
public import CatLib.Models.GradedHilbert.MarkedTable

/-! # Unitary equivalence classes of categorifications

The induced relation compares the daggers and unitary tensorators.
Forgetting this structure is injective on equivalence classes by
unitary replacement of a tensor equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v

theorem TensorCategory.isTensorEquivalent_iff_unitary {C D : Type*} [Category* C]
    [Category* D] [UFC C] [UFC D] :
    IsTensorEquivalent ℂ C D ↔
      ∃ (F : C ⥤ D) (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F := by
  constructor
  · intro t
    obtain ⟨e,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp t
    obtain ⟨G,k,i,q,b,g,_,p,s⟩ := Unitary.replace_equivalence e.functor
    exact ⟨G,k,b,g,q,p,s⟩
  · rintro ⟨F,m,a,l,q,_⟩
    exact ⟨F,m,IsFaithfulExactLinear.of_isEquivalence F,q⟩

namespace FusionTable.UnitaryRealization

variable {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)

/-- Unmarked unitary tensor equivalence. -/
def tensorSetoid : Setoid (UnitaryRealization.{u,v} h) :=
  (Realization.tensorSetoid ℂ h).comap toRealization

variable {h}

theorem tensorSetoid_iff (P Q : UnitaryRealization.{u,v} h) :
    (tensorSetoid h).r P Q ↔
      ∃ (F : P.C ⥤ Q.C) (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F :=
  (Realization.tensorSetoid_iff P.toRealization Q.toRealization).trans
    isTensorEquivalent_iff_unitary

theorem resize_equivalent (P : UnitaryRealization h) :
    IsTensorEquivalent ℂ (resize.{u,v} P).C P.C := by
  obtain ⟨e,m,q,_⟩ := resize_labels.{u,v} P
  exact isTensorEquivalent_iff_unitary.mpr ⟨e.functor,m,q⟩

variable (h)

def forget : Quotient (tensorSetoid.{u,v} h) → Quotient (Realization.tensorSetoid ℂ h) :=
  Quotient.map toRealization fun _ _ r => r

theorem forget_injective : Function.Injective (forget.{u,v} h) := by
  intro x y
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Q,rfl⟩ := Quotient.exists_rep y
  exact fun e => Quotient.sound (Quotient.exact e :
    (Realization.tensorSetoid ℂ h).r P.toRealization Q.toRealization)

def unitaryTensorCount := Nat.card (Quotient (tensorSetoid.{1,0} h))

/-- A unitary model realizes the same numbered table in any universes. -/
theorem of_model (P : Realization ℂ h)
    (U : GradedHilbert.UnitaryModel P.C) :
    ∃ Q : UnitaryRealization.{u,v} h, IsTensorEquivalent ℂ Q.C P.C := by
  let Q := h.unitaryRealization P.identification U
  exact ⟨resize.{u,v} Q,(resize_equivalent.{u,v} Q).trans U.tensorEquivalent⟩

/-- Image of the forgetful map on actual classes. -/
theorem mem_range_iff (P : Realization.{u,v} ℂ h) :
    Quotient.mk _ P ∈ Set.range (forget h) ↔ Nonempty (GradedHilbert.UnitaryModel P.C) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨Q,rfl⟩ := Quotient.exists_rep x
    exact GradedHilbert.UnitaryModel.of_tensor_equivalence
      ((Realization.tensorSetoid_iff Q.toRealization P).mp (Quotient.exact hx))
  · rintro ⟨U⟩
    obtain ⟨Q,e⟩ := of_model.{u,v} h P U
    exact ⟨Quotient.mk _ Q,Quotient.sound
      ((Realization.tensorSetoid_iff Q.toRealization P).mpr e)⟩

/-- When every pseudo-unitary class admits a unitary model, the unitary
quotient is exactly the intrinsic Perron fiber. -/
def perronEquiv (p : ∀ P : Realization.{u,v} ℂ h,
    IsPseudoUnitary P.C → Nonempty (GradedHilbert.UnitaryModel P.C)) :
    Quotient (tensorSetoid.{u,v} h) ≃ Realization.DimensionFiber h (t.globalFPDim : ℂ) := by
  refine quotientFiberEquiv _ _ _ toRealization
    (fun P => P.toRealization.pseudoUnitary_iff.mp (Unitary.pseudoUnitary P.C)) ?_
  intro P eq
  obtain ⟨Q,e⟩ := of_model.{u,v} h P (p P (P.pseudoUnitary_iff.mpr eq)).some
  exact ⟨Q,(Realization.tensorSetoid_iff Q.toRealization P).mpr e⟩

theorem unitaryTensorCount_eq (p : ∀ P : Realization.{1,0} ℂ h,
    IsPseudoUnitary P.C → Nonempty (GradedHilbert.UnitaryModel P.C)) :
    unitaryTensorCount h = Realization.pseudoUnitaryCount h :=
  Nat.card_congr (perronEquiv h p)

end FusionTable.UnitaryRealization
end CatLib
