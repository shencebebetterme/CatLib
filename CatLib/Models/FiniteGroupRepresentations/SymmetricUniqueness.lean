/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:31:20 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.BraidedRestriction
public import CatLib.TensorCategory.Tannaka.Uniqueness
public import CatLib.TensorCategory.Tannaka.RepresentationGroup
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Uniqueness of the group presenting a braided fusion category as Rep(G) -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (E : C ≌ FDRep k G) [E.functor.Additive] [E.functor.Linear k]

omit [IsAlgClosed k] [CharZero k] [Finite G] in
theorem rep_fiber : IsFiberFunctorBase k (underlying E.functor) := by
  let (X : C) : Projective X :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  have ex := exact_of_all_projective (underlying E.functor)
  exact ⟨inferInstance, inferInstance, ex.1, ex.2, fun X =>
    inferInstanceAs (FiniteDimensional k (E.functor.obj X))⟩

variable [BraidedCategory C] [E.functor.Braided]
    (P : C ≌ FDRep k H) [P.functor.Additive] [P.functor.Linear k] [P.functor.Braided]

include E P in
omit [CharZero k] in
/-- Two ordinary representation presentations of the same braided category
differ by restriction along a group isomorphism, up to monoidal isomorphism. -/
theorem group_unique_compatible :
    ∃ e : G ≃* H, ∃ i : E.functor ≅ P.functor ⋙ (braidedRestriction k e).equiv.functor,
      i.hom.IsMonoidal := by
  have hf : CommonFlip (underlying E.functor) (underlying P.functor) := fun X Y =>
    ⟨(β_ X Y).hom,
      congrArg (fun f => f.hom.hom) (Functor.LaxBraided.braided (F := E.functor) X Y),
      congrArg (fun f => f.hom.hom) (Functor.LaxBraided.braided (F := P.functor) X Y)⟩
  obtain ⟨i,hi⟩ := hf.exists_monoidalIso (rep_fiber E) (rep_fiber P)
  let j : TensorAut (underlying E.functor) ≃* TensorAut (underlying P.functor) :=
    Aut.autMulEquivOfIso (LaxMonoidalFunctor.isoMk i)
  let e := (actionAutEquiv E).trans (j.trans (actionAutEquiv P).symm)
  have comm (X : C) (g : G) :
      (act E.functor g).app X ≫ i.hom.app X = i.hom.app X ≫ (act P.functor (e g)).app X := by
    have eq : j (actionAut E.functor g) = actionAut P.functor (e g) := by
      rw [← actionAutEquiv_apply, ← actionAutEquiv_apply]
      exact ((actionAutEquiv P).apply_symm_apply _).symm
    have q := congrArg (fun t => t.asIso.hom.hom.app X) eq
    change i.inv.app X ≫ (act E.functor g).app X ≫ i.hom.app X =
      (act P.functor (e g)).app X at q
    rw [← q, Iso.hom_inv_id_app_assoc]
  let d : E.functor ≅ P.functor ⋙ (braidedRestriction k e).equiv.functor :=
    NatIso.ofComponents (fun X => Action.mkIso (InducedCategory.isoMk (i.app X))
      (fun g => InducedCategory.hom_ext (comm X g)))
      (fun {_ _} f => by
        apply Action.hom_ext
        apply InducedCategory.hom_ext
        exact i.hom.naturality f)
  refine ⟨e,d,?_⟩
  exact { unit := Action.hom_ext _ _ (InducedCategory.hom_ext
            (NatTrans.IsMonoidal.unit (τ := i.hom)))
          tensor := fun X Y => Action.hom_ext _ _ (InducedCategory.hom_ext
            (NatTrans.IsMonoidal.tensor (τ := i.hom) X Y)) }

include E P in
omit [CharZero k] in
theorem group_unique : Nonempty (G ≃* H) :=
  ⟨(group_unique_compatible E P).choose⟩

end CatLib.Tannaka
