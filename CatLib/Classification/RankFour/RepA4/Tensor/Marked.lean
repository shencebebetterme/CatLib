/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:31:08 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Model
public import CatLib.FusionCategory.Pointed.GradedAutomorphism

/-! # Recognition of the quotient with its orbit marking

Reconstruct a cocycle with the specified Klein labels. Applying an action
functor and then undoing its permutation realizes an equivalence preserving
every degree. This forces the ordinary cohomology class to be invariant.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory CategoricalGroupAction TensorCategory LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

namespace Triality
variable {D : Type*} [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction Three D] [TensorGroupAction ℂ Three D]
    {x : Klein → D}
    (move : ∀ g a, Nonempty ((act D g).obj (x a) ≅ x (rotate g a)))

include move in
theorem marked (hx : IsGroupOfSimples x) :
    ∃ (i : ZMod 2) (F : Plane i ⥤ D) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧
      F.IsEquivalence ∧ ∀ a, Nonempty (F.obj (line i a) ≅ x a) := by
  obtain ⟨η,d,n,J,jm,ja,jl,je,marks⟩ := hx.normalizedGradedEquivalence ℂ
  obtain ⟨i,p,_⟩ := recognized d n (fun g =>
    TwistedGradedVec.class_fixed d J marks (act D g) (rotate g) (move g))
  obtain ⟨K,kl,⟨km⟩,s⟩ := (TwistedGradedVec.equivalent_preserving_lines_iff (law i) d).mpr p
  let := Functor.additive_of_preserves_binary_products K.functor
  exact ⟨i,K.functor ⋙ J,inferInstance,inferInstance,inferInstance,inferInstance,
    fun a => ⟨J.mapIso (s a).some ≪≫ (marks a).some⟩⟩

end Triality
end CatLib.RankFour.RepA4
