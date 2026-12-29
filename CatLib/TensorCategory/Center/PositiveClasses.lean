/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:27:12 +08:00
-/
module

public import CatLib.TensorCategory.Center.PositiveUniqueness

/-! # The Picard subgroup of exact Morita classes -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open MonoidallyIsomorphic FusionCenter DualModuleCategory BraidedAutEquivClass
open Functor.LaxMonoidal
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C]
local notation "P" => Center.ofBraided C
open PositiveAction
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight

namespace PicardModule

theorem positiveTest (M : PicardModule k C) :
    (positiveInduction k C M.carrier).IsEquivalence :=
  (inductions_iff k C _).mpr M.invertible

/-- The same exact module with positive right translations. -/
def morita (M : PicardModule k C) : MoritaModule k C C where
  carrier := M.carrier
  exactAction := M.exactAction
  dual := PositiveAction.dual M.positiveTest

theorem positive (M : PicardModule k C) : of M.morita.transport ∈ trivialOn k (P) :=
  dual_fixes M.positiveTest

/-- Right-to-left center transport, in the convention of (44). -/
def positiveSymmetry (M : PicardModule k C) : trivialOn k (P) :=
  ⟨(of M.morita.transport)⁻¹,(trivialOn k (P)).inv_mem M.positive⟩

section Restriction
local notation "N" => reverseBraided (A := C)

/-- Restriction of the inverse center transport to the negative section. -/
theorem restrict_negative (M : PicardModule k C) (S : LinearBraidedEquivalence k C C)
    (w : restrictionHom k C M.positiveSymmetry = of S) :
    MonoidallyIsomorphic ((N) ⋙ M.morita.transport.symm.equiv.functor) (S.equiv.functor ⋙ N) := by
  have r := (restriction_eq_iff M.positiveSymmetry _).mp w
  change Restricts (N) (of M.morita.transport)⁻¹ (of S) at r
  rw [← of_symm] at r
  exact (restricts_of_iff (N) M.morita.transport.symm S).mp r

/-- The boundary action on the negative section cancels left-to-right
center transport, including the tensor and unit constraints. -/
theorem boundary_transport (M : PicardModule k C) (S : LinearBraidedEquivalence k C C)
    (w : restrictionHom k C M.positiveSymmetry = of S) :
    MonoidallyIsomorphic (S.equiv.functor ⋙ (N) ⋙ M.morita.transport.equiv.functor) (N) := by
  let E := M.morita.transport.equiv
  let := E.inverseMonoidal
  exact (assoc _ _ _).symm.trans <|
    ((M.restrict_negative S w).symm.whiskerRight _).trans <| (assoc _ _ _).trans <|
    ((counit E).whiskerLeft (N)).trans (rightUnitor (N))

end Restriction

variable [IsAlgClosed k]

theorem positiveSymmetry_eq_iff (M N : PicardModule k C) :
    M.positiveSymmetry = N.positiveSymmetry ↔ Nonempty (ModuleEquivalence C M.carrier N.carrier) := by
  rw [Subtype.ext_iff]
  change (of M.morita.transport)⁻¹ = (of N.morita.transport)⁻¹ ↔ _
  rw [inv_inj,of_eq_iff]
  constructor
  · intro w
    obtain ⟨a⟩ := M.morita.transport_injective N.morita w
    exact ⟨{ toModuleFunctor := a.functor.toModuleFunctor
             isEquivalence := a.toEquivalence.isEquivalence_functor }⟩
  · rintro ⟨T⟩
    obtain ⟨a⟩ := bimodule_of_left M.morita.dual N.morita.dual M.exactAction N.exactAction
      M.positive N.positive T
    exact M.morita.transport_congr N.morita a

theorem positiveSymmetry_surjective :
    Function.Surjective (positiveSymmetry (k := k) (C := C)) := by
  intro g
  let E := Quotient.out g.val
  have w : of E = g.val := Quotient.out_eq _
  obtain ⟨M,i⟩ := MoritaModule.transport_surjective E.symm
  have h : of M.transport = g.val⁻¹ :=
    (of_eq_iff.mpr i).trans ((of_symm E).trans (congrArg Inv.inv w))
  have p : of M.transport ∈ trivialOn k (P) := h.symm ▸ (trivialOn k (P)).inv_mem g.property
  let N : PicardModule k C :=
    ⟨M.carrier,M.exactAction,M.dual.indecomposable_of_finiteTensor M.exactAction,
      (inductions_iff k C _).mp (positive_invertible M.dual p)⟩
  obtain ⟨a⟩ := bimodule_of_left N.morita.dual M.dual N.exactAction M.exactAction
    N.positive p (ModuleEquivalence.refl C M.carrier)
  refine ⟨N,Subtype.ext ?_⟩
  change (of N.morita.transport)⁻¹ = g.val
  rw [of_eq_iff.mpr (N.morita.transport_congr M a),h,inv_inv]
end PicardModule

namespace PicardClasses
variable (k C) [IsAlgClosed k]

def positiveEquiv : PicardClasses k C ≃ trivialOn k (P) := by
  let f : PicardClasses k C → trivialOn k (P) :=
    Quotient.lift PicardModule.positiveSymmetry fun M N e => (M.positiveSymmetry_eq_iff N).mpr e
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · exact fun x y => Quotient.inductionOn₂ x y fun M N e =>
      Quotient.sound ((M.positiveSymmetry_eq_iff N).mp e)
  · intro g
    obtain ⟨M,e⟩ := PicardModule.positiveSymmetry_surjective g
    exact ⟨Quotient.mk _ M,e⟩

instance group : Group (PicardClasses k C) := (positiveEquiv k C).group

/-- Theorem 4.3 for the positive right action. -/
def positiveIso : PicardClasses k C ≃* trivialOn k (P) := (positiveEquiv k C).mulEquiv

/-- The map forgetting that the right action is positive. -/
def inclusion : PicardClasses k C →* MoritaClasses k C C :=
  (MoritaClasses.brauerPicard k C).symm.toMonoidHom.comp
    ((trivialOn k (P)).subtype.comp (positiveIso k C).toMonoidHom)

theorem inclusion_mk (M : PicardModule k C) :
    inclusion k C (Quotient.mk _ M) = MoritaClasses.ofModule k C M.morita := by
  apply (MoritaClasses.brauerPicard k C).injective
  exact (MoritaClasses.brauerPicard k C).apply_symm_apply _

theorem inclusion_injective : Function.Injective (inclusion k C) := fun _ _ h =>
  (positiveIso k C).injective <| Subtype.ext <| (MoritaClasses.brauerPicard k C).symm.injective h

theorem inclusion_range : (inclusion k C).range =
    (trivialOn k (P)).comap (MoritaClasses.brauerPicard k C).toMonoidHom := by
  ext x
  change (∃ y, inclusion k C y = x) ↔ MoritaClasses.brauerPicard k C x ∈ trivialOn k (P)
  have h (y : PicardClasses k C) :
      MoritaClasses.brauerPicard k C (inclusion k C y) = (positiveIso k C y).val :=
    (MoritaClasses.brauerPicard k C).apply_symm_apply _
  constructor
  · rintro ⟨y,rfl⟩
    rw [h]
    exact (positiveIso k C y).property
  · intro p
    obtain ⟨y,a⟩ := (positiveIso k C).surjective ⟨_,p⟩
    exact ⟨y,(MoritaClasses.brauerPicard k C).injective ((h y).trans (congrArg Subtype.val a))⟩

/-- The Picard product agrees with each balanced universal product
of the induced bimodules. -/
theorem mul_of_product (M N R : PicardModule k C)
    (T : BimoduleTensorProduct.{v,max u v} k C C C
      M.morita.carrier N.morita.carrier R.morita.carrier) :
    (Quotient.mk _ M : PicardClasses k C) * (Quotient.mk _ N : PicardClasses k C) =
      Quotient.mk _ R := by
  apply inclusion_injective k C
  rw [map_mul,inclusion_mk,inclusion_mk,inclusion_mk]
  exact MoritaClasses.mul_of_product _ _ _ T

/-- The boundary on classes for right-to-left center transport. -/
def positiveBoundary : PicardClasses k C →* BraidedAutEquivClass k C :=
  (restrictionHom k C).comp (positiveIso k C).toMonoidHom

variable {B : Type*} [Category* B] [Abelian B] [Linear k B]
    {T : DeligneTensorProduct.{v,max u v} k C C B}

/-- Corollary 4.6 with multiplication. -/
def positiveBoundaryIso (h : IsFactorizable k C T) :
    PicardClasses k C ≃* BraidedAutEquivClass k C :=
  (positiveIso k C).trans (factorizableRestriction h)

@[simp] theorem positiveBoundaryIso_apply (h : IsFactorizable k C T) (m : PicardClasses k C) :
    positiveBoundaryIso k C h m = positiveBoundary k C m := rfl

end PicardClasses
end CatLib
