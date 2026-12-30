/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:53:10 +08:00
-/
module

public import CatLib.Classification.PseudoUnitaryCounts
public import CatLib.FusionCategory.Grothendieck.BraidedOrbit

/-! # Counting braided classes in the pseudo-unitary fiber

The family need not have a chosen braiding or ribbon structure.
We count all its pseudo-unitary braidings, including degenerate ones.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v u' v' w

namespace FusionTable.BraidedRealization

variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
  {a d} (h : t.Laws a d)

theorem classDimension_resize (x : Quotient (braidedSetoid.{max u w,max v w,w} k h)) :
    classDimension (braidedClassesResize.{u,v,u',v'} k h x) = classDimension x := by
  rw [classDimension,Function.comp_apply,← tensorClassesResize_forgetBraiding,
    Realization.classDimension_resize]
  rfl

def dimensionFiberResize (z : k) :
    DimensionFiber.{max u w,max v w,w} h z ≃ DimensionFiber.{max u' w,max v' w,w} h z :=
  (braidedClassesResize.{u,v,u',v'} k h).subtypeEquiv fun x => by
    rw [classDimension_resize.{u,v,u',v'}]

end FusionTable.BraidedRealization

namespace FusionModel

variable (W : FusionModel.{u,v,0} ℂ → Prop)

abbrev PseudoUnitaryBraidedClasses :=
  Quotient (braidedRelation (fun P => W P ∧ IsPseudoUnitary P.carrier))

def pseudoUnitaryBraidedCount : ℕ := Nat.card (PseudoUnitaryBraidedClasses W)

end FusionModel

namespace FusionTable.Entry

variable {ι : Type*} (rows : ι → Entry) (sep : Separated rows)
    {W : FusionModel.{u,v,0} ℂ → Prop} (cover : ∀ P, W P ↔ Supported rows P)

def pseudoUnitaryBraidedClasses :
    FusionModel.PseudoUnitaryBraidedClasses W ≃
      Σ i, BraidedRealization.DimensionFiber.{u,v} (rows i).laws
        ((rows i).table.globalFPDim : ℂ) := by
  let B i := {P : BraidedRealization.{u,v} ℂ (rows i).laws // IsPseudoUnitary P.C}
  let V (P : FusionModel.{u,v,0} ℂ) := W P ∧ IsPseudoUnitary P.carrier
  let f (i) (P : B i) : FusionModel.Braidings V :=
    ⟨⟨⟨P.val.C⟩,(cover _).mpr ⟨i,⟨P.val.identification⟩⟩,P.property⟩,P.val.braiding⟩
  refine Equiv.trans ?_ (Equiv.sigmaCongrRight
    (fun i => BraidedRealization.pseudoUnitaryClasses (rows i).laws))
  refine quotientEquivSigma _ _ f (fun _ _ _ => Iff.rfl) ?_ ?_
  · rintro i j P Q ⟨E⟩
    exact sep i j (relabels_of_braided P.val Q.val E)
  · rintro ⟨P,b⟩
    obtain ⟨i,⟨d⟩⟩ := (cover _).mp P.property.1
    exact ⟨i,⟨.mk ⟨P.val.carrier,d⟩ (braiding := b),P.property.2⟩,
      (FusionModel.braidedRelation V).refl ⟨P,b⟩⟩

include sep cover in
theorem pseudoUnitaryBraidedCount_eq_sum [Fintype ι] :
    FusionModel.pseudoUnitaryBraidedCount W =
      ∑ i, BraidedRealization.pseudoUnitaryCount (rows i).laws := by
  let := fun i => (rows i).finite_braided.{1,0}
  let e := (pseudoUnitaryBraidedClasses rows sep cover).trans
    (Equiv.sigmaCongrRight fun i => BraidedRealization.dimensionFiberResize.{u,v,1,0}
      (rows i).laws ((rows i).table.globalFPDim : ℂ))
  unfold FusionModel.pseudoUnitaryBraidedCount BraidedRealization.pseudoUnitaryCount
  rw [Nat.card_congr e,Nat.card_sigma]

end FusionTable.Entry
end CatLib
