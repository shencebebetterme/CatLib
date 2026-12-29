/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:31:08 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Model
public import CatLib.FusionCategory.Pointed.TensorEquivalence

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
private theorem fixed {ω : Klein → Klein → Klein → ℂˣ} (h : IsAssociatorCocycle ω)
    (F : TwistedGradedVec ω h ⥤ D) [F.Monoidal] [F.Linear ℂ] [F.IsEquivalence]
    (marks : ∀ a, Nonempty (F.obj (GradedVec.line ℂ a) ≅ x a)) (g : Three) :
    h.cohomologyClass = (h.comap (rotate g).toMonoidHom).cohomologyClass := by
  let E := F.asEquivalence
  let : E.functor.Monoidal := (inferInstance : F.Monoidal)
  let : E.functor.Linear ℂ := (inferInstance : F.Linear ℂ)
  let := E.inverseMonoidal
  let := CategoryTheory.Equivalence.inverseLinear ℂ E
  let R := TwistedGradedVec.regrade (rotate g) h
  let J := F ⋙ act D g ⋙ E.inverse ⋙ R.functor
  apply (TwistedGradedVec.equivalent_preserving_lines_iff h _).mp
  refine ⟨J.asEquivalence,(inferInstance : J.Linear ℂ),⟨(inferInstance : J.Monoidal)⟩,fun a => ?_⟩
  let t := (act D g).mapIso (marks a).some ≪≫ (move g a).some ≪≫ (marks (rotate g a)).some.symm
  exact ⟨R.functor.mapIso (E.inverse.mapIso t ≪≫
    E.unitIso.symm.app (GradedVec.line ℂ (rotate g a))) ≪≫
      TwistedGradedVec.regradeLine (rotate g) h a⟩

include move in
theorem marked (hx : IsGroupOfSimples x) :
    ∃ (i : ZMod 2) (F : Plane i ⥤ D) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧
      F.IsEquivalence ∧ ∀ a, Nonempty (F.obj (line i a) ≅ x a) := by
  obtain ⟨ω,h,F,m,add,lin,eq,t⟩ := hx.gradedEquivalence ℂ
  obtain ⟨η,d,n,c⟩ := h.exists_normalized
  obtain ⟨R,rl,⟨rm⟩,r⟩ := (TwistedGradedVec.equivalent_preserving_lines_iff d h).mpr
    ((h.cohomologyClass_eq_iff d).mpr c).symm
  let J := R.functor ⋙ F
  have marks (a) : Nonempty (J.obj (GradedVec.line ℂ a) ≅ x a) :=
    ⟨F.mapIso (r a).some ≪≫ (t a).some⟩
  obtain ⟨i,p,_⟩ := recognized d n (fixed move d J marks)
  obtain ⟨K,kl,⟨km⟩,s⟩ := (TwistedGradedVec.equivalent_preserving_lines_iff (law i) d).mpr p
  let := Functor.additive_of_preserves_binary_products R.functor
  let := Functor.additive_of_preserves_binary_products K.functor
  exact ⟨i,K.functor ⋙ J,inferInstance,inferInstance,inferInstance,inferInstance,
    fun a => ⟨J.mapIso (s a).some ≪≫ (marks a).some⟩⟩

end Triality
end CatLib.RankFour.RepA4
