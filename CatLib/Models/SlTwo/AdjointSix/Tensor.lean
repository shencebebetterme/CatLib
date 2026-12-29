/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:23:50 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Frame
public import CatLib.TensorCategory.Functor.Equivalence

/-! # The tensor equivalence criterion at level six

The two non-invertible objects can be interchanged. Every matching of
these labels lifts to a tensor equivalence exactly when the shifted loop
parameters agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open CategoryTheory MonoidalCategory FSymbol
set_option backward.isDefEq.respectTransparency false

/-- The nonidentity symmetry of the fusion table. -/
def swap : Equiv.Perm Label := Equiv.swap 2 3

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = rule)

include h

theorem swapped : categoryTable ℂ (swap.trans e) = rule := by
  have a : ∀ i j t, rule (swap i) (swap j) (swap t) = rule i j t := by decide +kernel
  funext i j t
  change categoryTable ℂ e (swap i) (swap j) (swap t) = _
  rw [h,a]

/-- The generator is recognizable up to the interchange of the two
non-invertible simples. -/
theorem generator (f : Label ≃ SimpleClass C) (g : categoryTable ℂ f = rule) :
    e 2 = f 2 ∨ e 2 = f 3 := by
  let σ := e.trans f.symm
  have t (a b c) : allows a b c ↔ allows (σ a) (σ b) (σ c) := by
    change rule a b c = 1 ↔ rule (σ a) (σ b) (σ c) = 1
    conv_lhs => rw [← h]
    conv_rhs => rw [← g]
    simp only [σ,categoryTable,Equiv.trans_apply,Equiv.apply_symm_apply]
  simpa only [σ,Equiv.trans_apply,Equiv.apply_symm_apply] using
    (FreeInvolution.label_images false σ t).2.imp (congrArg f) (congrArg f)

theorem parameter_independent (f : Label ≃ SimpleClass C) (g : categoryTable ℂ f = rule) :
    parameter e h = parameter f g := by
  let := pairing e h 2
  have key (i : Label) [ExactPairing (f i).rep (f i).rep] (t : e 2 = f i)
      (l : η_ (f i).rep (f i).rep ≫ ε_ (f i).rep (f i).rep =
        (parameter f g + 1) • 𝟙 (𝟙_ C)) : parameter e h = parameter f g := by
    have z := SelfPairing.map_iso (X := (e 2).rep) (Z := (f i).rep) (𝟭 C) (eqToIso (congrArg SimpleClass.rep t))
      (fun m => ⟨endScalar ℂ m,(HasScalarEnd.smul_id m).symm⟩) (loop_two e h)
    have := FusionCategory.simpleUnit (C := C) ℂ
    exact add_right_cancel (smul_left_injective ℂ (id_nonzero (𝟙_ C)) (z.symm.trans l))
  rcases generator e h f g with a|a
  · let := pairing f g 2
    exact key 2 a (loop_two f g)
  · let := pairing f g 3
    exact key 3 a (loop_three f g)

variable {D : Type*} [Category* D] [FusionCategory ℂ D]
    (f : Label ≃ SimpleClass D) (g : categoryTable ℂ f = rule)

include g

attribute [local instance] Abelian.hasFiniteBiproducts

theorem tensor_labels (a : parameter e h = parameter f g) :
    ∃ (F : C ⥤ D) (_ : F.Monoidal) (_ : F.Additive), F.Linear ℂ ∧ F.IsEquivalence ∧
      ∀ i, Nonempty (F.obj (e i).rep ≅ (f i).rep) := by
  obtain ⟨P⟩ := frame e h
  obtain ⟨Q⟩ := frame f g
  have same := P.adm.unique P.pivots Q.adm Q.pivots
    (by rw [Frame.vacuum e h P,Frame.vacuum f g Q,a])
  obtain ⟨E,l,⟨m⟩,r⟩ := P.R.tensor_equivalence Q.R same P.unital Q.unital P.gen Q.gen
  rw [P.labels,Q.labels] at r
  exact ⟨E.functor,m,Functor.additive_of_preserves_binary_products _,l,inferInstance,r⟩

theorem tensor_iff : TensorCategory.IsTensorEquivalent ℂ C D ↔
    parameter e h = parameter f g := by
  constructor
  · rintro ⟨F,m,t,z⟩
    have := t.additive
    have := t.linear
    have : F.asEquivalence.functor.Additive := t.additive
    have : F.asEquivalence.functor.Linear ℂ := t.linear
    have : F.asEquivalence.functor.Monoidal := m
    let k := e.trans (SimpleClass.equivOfEquivalence F.asEquivalence)
    have l : categoryTable ℂ k = rule :=
      (categoryTable_of_equivalence F.asEquivalence e).trans h
    refine Eq.trans ?_ (parameter_independent k l f g)
    let := pairing e h 2
    let := pairing k l 2
    have q : F.obj (e 2).rep ≅ (k 2).rep := (SimpleClass.mapRepIso F (e 2)).symm
    have a := SelfPairing.map_iso F q
      (fun u => ⟨endScalar ℂ u,(HasScalarEnd.smul_id u).symm⟩) (loop_two e h)
    have := FusionCategory.simpleUnit (C := D) ℂ
    exact add_right_cancel (smul_left_injective ℂ (id_nonzero (𝟙_ D))
      (a.symm.trans (loop_two k l)))
  · intro x
    obtain ⟨F,m,b,l,t,-⟩ := tensor_labels e h f g x
    exact ⟨F,m,IsFaithfulExactLinear.of_isEquivalence F,t⟩

end CatLib.RankFour.AdjointSix
