/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:37:00 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivariantization
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence
public import CatLib.TensorCategory.Equivariantization.PseudoUnitary

/-! # Unitary models compatible with an equivariantization equivalence -/

@[expose] public section
namespace CatLib.GradedHilbert.UnitaryModel
open CategoryTheory CategoricalGroupAction TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {G C D : Type*} [Group G] [Fintype G]
    [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction G D] [TensorGroupAction ℂ G D]
    (E : C ≌ EquivariantObject G D)
    [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal]

/-- The quotient functor via any given equivalence lifts to a faithful
unitary tensor functor on the Hilbert representatives. -/
theorem realizesForget_along (U : UnitaryModel D) :
    ∃ V : UnitaryModel C, U.RealizesForget G (V.postcompose E) := by
  obtain ⟨W,F,m,a,l,f,q,u,w⟩ := U.exists_equivariantization G
  let := E.inverseMonoidal
  let : E.symm.functor.Additive := E.inverse.additive_of_preserves_binary_products
  let : E.symm.functor.Linear ℂ := inferInstanceAs (E.inverse.Linear ℂ)
  let : E.symm.functor.Monoidal := inferInstanceAs E.inverse.Monoidal
  let H := W.tensorEquivalence.functor
  let K := EquivariantObject.forget G D
  let s : ((H ⋙ E.inverse) ⋙ E.functor) ≅ H :=
    Functor.associator H E.inverse E.functor ≪≫
      Functor.isoWhiskerLeft H E.counitIso ≪≫ Functor.rightUnitor H
  have sm : s.hom.IsMonoidal := by
    let : E.counitIso.hom.IsMonoidal := inferInstanceAs E.counit.IsMonoidal
    change NatTrans.IsMonoidal ((Functor.associator H E.inverse E.functor).hom ≫
      Functor.whiskerLeft H E.counitIso.hom ≫ (Functor.rightUnitor H).hom)
    infer_instance
  refine ⟨W.postcompose E.symm,F,m,a,l,f,q,Functor.isoWhiskerRight s K ≪≫ u,?_⟩
  change NatTrans.IsMonoidal (Functor.whiskerRight s.hom K ≫ u.hom)
  infer_instance

/-- Pseudo-unitarity descends through the comparison. If the quotient
category admits a unitary model whenever pseudo-unitary, then the given
comparison and its forgetful functor can be realized simultaneously. -/
theorem of_pseudoUnitary_along
    (lift : IsPseudoUnitary D → Nonempty (UnitaryModel D)) (p : IsPseudoUnitary C) :
    ∃ (U : UnitaryModel D) (V : UnitaryModel C), U.RealizesForget G (V.postcompose E) := by
  have t : IsTensorEquivalent ℂ C (EquivariantObject G D) :=
    (isTensorEquivalent_iff ℂ _ _).mpr ⟨E,inferInstance,inferInstance,inferInstance⟩
  obtain ⟨U⟩ := lift ((EquivariantObject.pseudoUnitary_iff G D).mp (t.pseudoUnitary_iff.mp p))
  exact ⟨U,realizesForget_along E U⟩

end CatLib.GradedHilbert.UnitaryModel
