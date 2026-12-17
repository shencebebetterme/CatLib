/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:42:08 +08:00
-/
import CatLib.TensorCategory.Tannaka.DeligneClassification

/-! # EGNO 9.9.22(ii), 9.9.25 and 9.9.26 -/

open CategoryTheory CatLib CatLib.Tannaka
universe w

example {k : Type w} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [SymmetricCategory C]
    {F G : C ⥤ ModuleCat.{w} k} [F.Braided] [G.Braided]
    (hF : IsFiberFunctor k F) (hG : IsFiberFunctor k G) :
    ∃ e : F ≅ G, e.hom.IsMonoidal :=
  exists_monoidalIso_of_braided hF hG

example {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [SymmetricCategory C]
    {F G : C ⥤ ModuleCat.{w} k} [F.Monoidal] [G.Monoidal]
    {z : TensorAut F} {t : TensorAut G} (hF : IsSuperFiberFunctor F z)
    (hG : IsSuperFiberFunctor G t) :
    ∃ e : TensorAut F ≃* TensorAut G, e z = t := by
  obtain ⟨i, hi, even⟩ := hF.exists_evenIso hG
  exact exists_equiv_of_evenIso i even

#print axioms CatLib.Tannaka.exists_groupLike
#print axioms Representative.mixed_cocommutative
#print axioms Representative.isMonoidal_transform
#print axioms isIso_of_monoidal
#print axioms Representative.exists_monoidalIso
#print axioms CommonFlip.exists_monoidalIso
#print axioms exists_monoidalIso_of_braided
#print axioms Parity.exists_superFiberFunctor_of_koszul
#print axioms Parity.isSuperTannakian_of_koszul
#print axioms IsSuperFiberFunctor.same_parity
#print axioms IsSuperFiberFunctor.parity_of_koszul
#print axioms IsSuperFiberFunctor.exists_evenIso_of_lift
#print axioms TensorAut.preEquiv
#print axioms TensorAut.postEquiv
#print axioms superFiberFunctor_of_rep
#print axioms isSuperTannakian_of_rep
#print axioms actionAutEquiv
#print axioms actionAutEquiv_apply
#print axioms actionAut_lifts
#print axioms exists_equiv_of_evenIso
#print axioms IsSuperFiberFunctor.equiv_of_rep
#print axioms super_pair_unique
#print axioms exists_tannakian_koszul
#print axioms isSuperTannakian_of_symmetric_over
#print axioms IsSuperFiberFunctor.lifts_over
#print axioms IsSuperFiberFunctor.exists_evenIso
#print axioms IsSuperFiberFunctor.reconstruct_over
#print axioms exists_super_rep_equivalence_over
