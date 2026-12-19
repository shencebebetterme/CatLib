/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:20:38 +08:00
-/
module

public import CatLib.FusionCategory.Morita.OneSidedCriterion

/-! # The stabilizer and its boundary on one-sided bimodule classes -/

@[expose] public section
noncomputable section
namespace CatLib.InvertibleBimoduleClass
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open FusionCenter DualModuleCategory MonoidallyIsomorphic
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open FiniteSemisimpleBimoduleCategory
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
local notation "E" => exchange C
local notation "S" => BraidedAutEquivClass.trivialOn k (Center.ofBraided C)

/-- Classes admitting the braided right action. -/
def OneSided (x : InvertibleBimoduleClass.{u+1,u} k C C) : Prop := ∃ M : InvertibleBimoduleRepresentative.{u+1,u} k C C, of M = x ∧ M.val.IsOneSided

theorem oneSided_iff (t : BraidingTwist C) (x : InvertibleBimoduleClass.{u+1,u} k C C) :
    x.OneSided ↔ x.centerAction ∈ BraidedAutEquivClass.trivialOn k (reverseBraided (A := C)) := by
  constructor
  · rintro ⟨M,rfl,s⟩
    exact Subgroup.inv_mem _ ((oneSided_iff_negative t M.property).mp s)
  · induction x using Quotient.inductionOn with
    | _ M =>
      intro h
      exact ⟨M,rfl,(oneSided_iff_negative t M.property).mpr ((Subgroup.inv_mem_iff _).mp h)⟩

theorem oneSided_of_iff (t : BraidingTwist C) (M : InvertibleBimoduleRepresentative.{u+1,u} k C C) :
    (of M).OneSided ↔ M.val.IsOneSided := by
  rw [oneSided_iff t,oneSided_iff_negative t M.property]
  exact Subgroup.inv_mem_iff _

variable {x y z : InvertibleBimoduleClass.{u+1,u} k C C}

theorem IsProduct.oneSided (p : IsProduct x y z) (t : BraidingTwist C)
    (a : x.OneSided) (b : y.OneSided) : z.OneSided := by
  rw [oneSided_iff t,p.centerAction_eq]
  exact Subgroup.mul_mem _ ((oneSided_iff t _).mp a) ((oneSided_iff t _).mp b)

/-- The class of the induced symmetry is independent of the representative. -/
def OneSided.stabilizer (a : x.OneSided) : S :=
  a.choose_spec.2.stabilizer a.choose.property

theorem OneSided.stabilizer_of (M : InvertibleBimoduleRepresentative.{u+1,u} k C C) (a : (of M).OneSided) (s : M.val.IsOneSided) :
    a.stabilizer = s.stabilizer M.property := by
  let L := a.choose
  have e : of L = of M := a.choose_spec.1
  have w : MonoidallyIsomorphic L.property.centerEquivalence.equiv.functor
      M.property.centerEquivalence.equiv.functor :=
    BraidedAutEquivClass.of_eq_iff.mp (congrArg (centerTransport (k := k)) e)
  apply Subtype.ext
  change BraidedAutEquivClass.of (a.choose_spec.2.symmetry L.property) =
    BraidedAutEquivClass.of (s.symmetry M.property)
  exact BraidedAutEquivClass.of_eq_iff.mpr <|
    (a.choose_spec.2.symmetry_transport L.property).trans <|
    ((w.whiskerRight (E)).whiskerLeft (E)).trans (s.symmetry_transport M.property).symm

theorem IsProduct.stabilizer (p : IsProduct x y z) (t : BraidingTwist C)
    (a : x.OneSided) (b : y.OneSided) :
    (p.oneSided t a b).stabilizer = b.stabilizer * a.stabilizer := by
  obtain ⟨M,N,P,rfl,rfl,rfl,⟨T⟩⟩ := p
  have s := (oneSided_of_iff t M).mp a
  have r := (oneSided_of_iff t N).mp b
  have d := s.product t M.property N.property P.property r T
  rw [OneSided.stabilizer_of P _ d,OneSided.stabilizer_of N _ r,OneSided.stabilizer_of M _ s]
  exact s.stabilizer_product t M.property N.property P.property r d T

theorem IsProduct.boundary (p : IsProduct x y z) (t : BraidingTwist C)
    (a : x.OneSided) (b : y.OneSided) :
    restrictionHom k C (p.oneSided t a b).stabilizer =
      restrictionHom k C b.stabilizer * restrictionHom k C a.stabilizer := by
  rw [p.stabilizer t a b,map_mul]


theorem oneSided_regular (t : BraidingTwist C) :
    (regular k C).OneSided := by
  rw [oneSided_iff t,centerAction_regular]
  exact Subgroup.one_mem _

theorem stabilizer_regular (t : BraidingTwist C) :
    (oneSided_regular (k := k) t).stabilizer = 1 := by
  have a := oneSided_regular (k := k) t
  have w := (isProduct_regular (regular k C)).stabilizer t a a
  exact mul_right_cancel (w.symm.trans (one_mul a.stabilizer).symm)

end CatLib.InvertibleBimoduleClass
