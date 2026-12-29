/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:22:35 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Crossings
public import CatLib.FusionCategory.Pointed.LineatorCorrection
public import CatLib.TensorCategory.Equivariantization.LineatorEquivalence

/-! # Tensor rigidity of triality on a pointed category

A tensor equivalence preserving the labelled three-cycle lifts to the
equivariantizations. This applies to the trivial and to the nontrivial
invariant associator without any braiding hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory CategoricalGroupAction TensorCategory LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    [CategoricalGroupAction Three C] [TensorGroupAction ℂ Three C]
    [CategoricalGroupAction Three D] [TensorGroupAction ℂ Three D]
    {x : Klein → C} (hx : IsGroupOfSimples x)
    (rot : ∀ g a, Nonempty ((act C g).obj (x a) ≅ x (rotate g a)))
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (move : ∀ g a, Nonempty ((act D g).obj (F.obj (x a)) ≅ F.obj (x (rotate g a))))

include hx rot move in
theorem triality_equivalence [F.IsEquivalence] :
    IsTensorEquivalent ℂ (EquivariantObject Three C) (EquivariantObject Three D) := by
  obtain ⟨u,m⟩ := triality_monoidal hx rot F move
  have power : ∃ n : ℕ, ∀ χ : Klein →* ℂˣ, (χ ^ Fintype.card Three) ^ n = χ := by
    refine ⟨1,fun χ => ?_⟩
    rw [card_three]
    apply MonoidHom.ext
    intro a
    simp only [MonoidHom.pow_apply,pow_one]
    rw [← map_pow,
      show a ^ 3 = a by rw [pow_succ,Klein.square,one_mul]]
  obtain ⟨v,n,p⟩ := Lineator.coherent_of_card_pow rotate hx rot u power
  exact Lineator.tensor_equivalence v p ℂ n

end CatLib.RankFour.RepA4
