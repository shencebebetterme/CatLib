/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:18:55 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.ScalarAction
public import CatLib.Models.IzumiXu.Galois.Simultaneous

/-! # Two simultaneous scalar orbits on the pairs of Izumi–Xu tensor classes -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open FusionTable Galois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- One tensor class for each multiplicity. -/
abbrev Pair := Quotient (tensorRel .three) × Quotient (tensorRel .six)

def jointAction (σ : ℂ ≃+* ℂ) : Equiv.Perm Pair :=
  (Realization.onTensor σ).prodCongr (Realization.onTensor σ)

def relativePhase (x : Pair) : Bool :=
  (tensorClasses .three x.1).1 ^^ (tensorClasses .six x.2).1

private theorem move_iff (s : Branch) (σ : ℂ ≃+* ℂ) (x y : Quotient (tensorRel s)) :
    Realization.onTensor σ x = y ↔
      coordinate s σ = Galois.translate (tensorClasses s x) (tensorClasses s y) := by
  rw [← (tensorClasses s).injective.eq_iff,tensorClasses_onTensor,translate_eq_iff]

private theorem xor_switch (a b c d : Bool) : (a ^^ b) = (c ^^ d) ↔ (a ^^ c) = (b ^^ d) := by
  revert a b c d
  decide +kernel

/-- A single change of scalars connects two ordered pairs of tensor
classes exactly when their relative phases agree. -/
theorem joint_iff (x y : Pair) :
    (∃ σ, jointAction σ x = y) ↔ relativePhase x = relativePhase y := by
  have p (σ : ℂ ≃+* ℂ) : jointAction σ x = y ↔
      Realization.onTensor σ x.1 = y.1 ∧ Realization.onTensor σ x.2 = y.2 := Prod.ext_iff
  simp only [p,move_iff,simultaneous,translate_apply,relativePhase]
  exact xor_switch _ _ _ _

def jointOrbit : Setoid Pair where
  r x y := ∃ σ, jointAction σ x = y
  iseqv := by
    constructor
    · intro x; exact (joint_iff x x).2 rfl
    · intro x y h; exact (joint_iff y x).2 ((joint_iff x y).1 h).symm
    · intro x y z h g
      exact (joint_iff x z).2 (((joint_iff x y).1 h).trans ((joint_iff y z).1 g))

theorem jointClassified : ClassifiedBy jointOrbit relativePhase (fun _ => True) where
  exists_iff b := iff_of_true trivial
    ⟨(four .three (false,false),four .six (b,false)),by simp [relativePhase]⟩
  equiv_iff := joint_iff

theorem joint_orbit_count : Nat.card (Quotient jointOrbit) = 2 := by
  rw [Nat.card_congr jointClassified.labelsEquiv]
  simp

theorem joint_orbit_size (x : Pair) : Nat.card {y // jointOrbit.r x y} = 8 := by
  let e : Pair ≃ (Bool × Bool) × (Bool × Bool) := (tensorClasses .three).prodCongr (tensorClasses .six)
  let f := e.subtypeEquiv (p := fun y => jointOrbit.r x y)
    (q := fun y : (Bool × Bool) × (Bool × Bool) => relativePhase x = (y.1.1 ^^ y.2.1)) (fun y => joint_iff x y)
  rw [Nat.card_congr f]
  generalize relativePhase x = a
  cases a <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel

theorem same_action (s : Branch) {σ τ : ℂ ≃+* ℂ} (x : Quotient (tensorRel s))
    (h : Realization.onTensor σ x = Realization.onTensor τ x) :
    Realization.onTensor (h := (row s).table_laws) σ = Realization.onTensor.{1,0} τ := by
  have q := ((move_iff s σ x _).1 h).trans ((move_iff s τ x _).1 rfl).symm
  ext y
  apply (tensorClasses s).injective
  rw [tensorClasses_onTensor,tensorClasses_onTensor,q]

/-- Evaluation at a pair identifies the joint permutation group with
its orbit. In particular the image has order eight. -/
def jointRangeEquiv (x : Pair) : Set.range jointAction ≃ {y // jointOrbit.r x y} := by
  let f (g : Set.range jointAction) : {y // jointOrbit.r x y} :=
    ⟨g.val x,by obtain ⟨σ,h⟩ := g.property; exact ⟨σ,congrArg (fun u : Equiv.Perm Pair => u x) h⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨_,σ,rfl⟩ ⟨_,τ,rfl⟩ h
    have eq : jointAction σ x = jointAction τ x := congrArg Subtype.val h
    exact Subtype.ext (congrArg₂ Equiv.prodCongr
      (same_action .three x.1 (congrArg Prod.fst eq)) (same_action .six x.2 (congrArg Prod.snd eq)))
  · rintro ⟨_,σ,rfl⟩
    exact ⟨⟨_,σ,rfl⟩,rfl⟩

theorem joint_image_card : Nat.card (Set.range jointAction) = 8 := by
  let x : Pair := (four .three (false,false),four .six (false,false))
  exact (Nat.card_congr (jointRangeEquiv x)).trans (joint_orbit_size x)

end CatLib.IzumiXu.Classification
