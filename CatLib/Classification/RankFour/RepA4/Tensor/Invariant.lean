/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:37:42 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Table
public import CatLib.TensorCategory.Pivotal.SelfPairingTrace
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # A tensor invariant of the exceptional simple

The three-dimensional simple is unique, hence self-dual. Its closed
self-pairing defines a scalar intrinsic to the tensor category, with no
chosen braiding or pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table
open TensorCategory

variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
    {f : Fin 4 ≃ SimpleClass D} (s : categoryTable ℂ f = T)

include h in
theorem exceptional_iso {X : C} [Simple X] (d : fusionFPDim ℂ X = 3) :
    Nonempty ((e 1).rep ≅ X) := by
  have t := (fusionFPDim_iso ℂ (SimpleClass.repOfIso X)).trans d
  have q : SimpleClass.of X = e 1 := by
    obtain ⟨a,p⟩ := e.surjective (SimpleClass.of X)
    rw [← p,fpDim h] at t
    have a1 : a = 1 := of_not_not fun n => by norm_num [dimensions,n] at t
    exact p.symm.trans (congrArg e a1)
  exact ⟨eqToIso (congrArg SimpleClass.rep q.symm) ≪≫ SimpleClass.repOfIso X⟩

include h in
theorem exceptional_self_dual : Nonempty ((e 1).rep ≅ ((e 1).repᘁ : C)) := by
  let := simple_rightDual ℂ (e 1).rep
  apply exceptional_iso h
  rw [fusionFPDim_dual_rep,fpDim h]
  norm_num [dimensions]

@[instance_reducible] def pairing : ExactPairing (e 1).rep (e 1).rep :=
  exactPairingCongrRight (exceptional_self_dual h).some

def loop : ℂ := pairingTrace ℂ (pairing h) (pairing h)

include h s in
theorem tensor_exceptional (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.IsEquivalence] :
    Nonempty (F.obj (e 1).rep ≅ (f 1).rep) := by
  let := simple_obj F (e 1).rep
  apply Nonempty.map Iso.symm
  apply exceptional_iso s
  rw [fusionFPDim_map ℂ F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm,fpDim h]
  norm_num [dimensions]

theorem loop_eq (eq : IsTensorEquivalent ℂ C D) : loop h = loop s := by
  obtain ⟨F,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp eq
  obtain ⟨p,t⟩ := SelfPairing.transport_trace ℂ F.functor (pairing h)
    (tensor_exceptional h s F.functor).some
  exact t.trans (SelfPairing.trace_eq_of_iso ℂ p (pairing s) (Iso.refl _))

end CatLib.RankFour.RepA4
