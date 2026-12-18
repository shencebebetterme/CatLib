/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:31:20 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Uniqueness
public import CatLib.TensorCategory.Tannaka.RepresentationGroup
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Uniqueness of the group presenting a braided fusion category as Rep(G) -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory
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
theorem group_unique : Nonempty (G ≃* H) := by
  have hf : CommonFlip (underlying E.functor) (underlying P.functor) := fun X Y =>
    ⟨(β_ X Y).hom,
      congrArg (fun f => f.hom.hom) (Functor.LaxBraided.braided (F := E.functor) X Y),
      congrArg (fun f => f.hom.hom) (Functor.LaxBraided.braided (F := P.functor) X Y)⟩
  obtain ⟨i,hi⟩ := hf.exists_monoidalIso (rep_fiber E) (rep_fiber P)
  exact ⟨(actionAutEquiv E).trans ((Aut.autMulEquivOfIso
    (LaxMonoidalFunctor.isoMk i)).trans (actionAutEquiv P).symm)⟩

end CatLib.Tannaka
