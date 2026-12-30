/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:42:48 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorEquivalence
public import CatLib.FusionCategory.FusionMultiplicity.RelabelPullback
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Tensor equivalences induced by changes of vertices and labels -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I J M k : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype M] [DecidableEq M] [Field k] {N : Rules I M} {P : Rules J M}
  (A : N.Recoupling k)

theorem Recoupling.change_basis (u : N.VertexGauge k) :
    IsTensorEquivalent k A.Space (u • A).Space :=
  (isTensorEquivalent_iff k _ _).mpr
    ⟨VertexGauge.equivalence u A,inferInstance,Functor.additive_of_preserves_binary_products _,
      inferInstance⟩

theorem Recoupling.equal_systems (B : N.Recoupling k) (h : A = B) :
    IsTensorEquivalent k A.Space B.Space := by
  subst B
  exact ⟨𝟭 _,inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

theorem Relabel.equivalent (e : N.Relabel P) (B : P.Recoupling k) :
    IsTensorEquivalent k B.Space (e.pullback B).Space :=
  (isTensorEquivalent_iff k _ _).mpr
    ⟨e.equivalence (A := e.pullback B) (B := B) (fun _ _ _ _ _ _ => rfl),
      inferInstance,Functor.additive_of_preserves_binary_products _,inferInstance⟩

end CatLib.FusionMultiplicity.Rules
