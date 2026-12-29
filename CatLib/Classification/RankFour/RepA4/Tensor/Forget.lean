/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:41:13 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Comparison
public import CatLib.Classification.RankFour.RepA4.Tensor.Model
public import CatLib.Classification.RankFour.RepA4.Ordinary
import CatLib.FusionCategory.Pointed.TensorEquivalence

/-! # Forgetting the braiding on the two triality lifts

Both spin assignments have the trivial associator on the Klein group.
The tensor comparison of actions therefore identifies both underlying
fusion categories with the zero row and hence with ordinary Rep(A₄).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory CategoricalGroupAction TensorCategory LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open AbelianThreeCocycle

private theorem cyclic_trivial (q : quadraticForms (Cyclic 2) ℂˣ)
    (sq : q.val (Cyclic.gen 2) ^ 2 = 1) (a b c : Cyclic 2) :
    (Cyclic.cocycle q).val.1 a b c = 1 := by
  let z := q.val (Cyclic.gen 2)
  change z ^ ((a.toAdd.val : ℤ) * ((b.toAdd.val : ℤ) + c.toAdd.val - (b*c).toAdd.val)) = 1
  obtain ⟨n,e⟩ := zmod_carry b c
  rw [e,mul_left_comm,zpow_mul,zpow_natCast]
  change (q.val (Cyclic.gen 2) ^ 2) ^ _ = 1
  rw [sq,one_zpow]

private theorem klein_trivial (q : quadraticForms Klein ℂˣ)
    (sq : ∀ a, q.val a ^ 2 = 1) (a b c : Klein) :
    (Klein.cocycle q).val.1 a b c = 1 := by
  change 1 * ((Cyclic.cocycle (pullForm Klein.inl q)).val.1 (Klein.fst a) (Klein.fst b) (Klein.fst c) *
    (Cyclic.cocycle (pullForm Klein.inr q)).val.1 (Klein.snd a) (Klein.snd b) (Klein.snd c)) = 1
  rw [cyclic_trivial _ (sq _),cyclic_trivial _ (sq _),one_mul,mul_one]

theorem underlying_associator (b : Bool) :
    (cocycle b).val.1 = Triality.associator 0 := by
  funext a c d
  have zero : Triality.associator 0 a c d = 1 := by
    simp [Triality.associator,Klein.associator,Klein.exponent]
  rw [zero]
  cases b
  · rfl
  · apply klein_trivial Label.threeFermion.form.toQuadraticForm
    intro x
    change Label.threeFermion.form.q x ^ 2 = 1
    rw [← Label.cocycle_self]
    change (cocycle true).val.2 x x ^ 2 = 1
    rw [diagonal]
    split <;> simp [spin_sq]

private theorem plane_change (b : Bool) :
    ∃ (F : Triality.Plane 0 ⥤ Plane b) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧
      F.IsEquivalence ∧ ∀ a, Nonempty (F.obj (Triality.line 0 a) ≅ line b a) := by
  have eq : (Triality.law 0).cohomologyClass =
      (cocycle b).property.pentagon.cohomologyClass :=
    congrArg (fun v : {ω : Klein → Klein → Klein → ℂˣ // IsAssociatorCocycle ω} =>
        v.property.cohomologyClass)
      (show (⟨_, Triality.law 0⟩ : {ω : Klein → Klein → Klein → ℂˣ // IsAssociatorCocycle ω}) =
          ⟨_,(cocycle b).property.pentagon⟩ from Subtype.ext (underlying_associator b).symm)
  obtain ⟨E,l,⟨m⟩,p⟩ := (TwistedGradedVec.equivalent_preserving_lines_iff _ _).mpr eq
  exact ⟨E.functor,m,Functor.additive_of_preserves_binary_products _,l,
    E.isEquivalence_functor,p⟩

theorem forget_model (b : Bool) : IsTensorEquivalent ℂ (Triality.Model 0) (Model b) := by
  let := (triality b).lift.action
  let := (triality b).lift.tensor
  obtain ⟨F,m,a,l,e,p⟩ := plane_change b
  exact triality_equivalence (Triality.lines 0) (Triality.act_line 0) F
    (fun g z => ⟨(act (Plane b) g).mapIso (p z).some ≪≫
      ((triality b).acts g z).some ≪≫ (p (rotate g z)).some.symm⟩)

local instance : NeZero (Nat.card (alternatingGroup (Fin 4)) : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

theorem zero_ordinary : IsTensorEquivalent ℂ (Triality.Model 0) Ordinary :=
  (forget_model false).trans ((model_ordinary_iff false).mpr rfl).isTensorEquivalent

theorem tensor_of_braided {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repA4.table) :
    IsTensorEquivalent ℂ C Ordinary := by
  obtain ⟨b,⟨E⟩,_⟩ := braided_normal_form h
  have eq : IsTensorEquivalent ℂ C (Model b) := (isTensorEquivalent_iff ℂ _ _).mpr
    ⟨E.equiv,inferInstance,inferInstance,inferInstance⟩
  exact eq.trans ((forget_model b).symm.trans zero_ordinary)

end CatLib.RankFour.RepA4
