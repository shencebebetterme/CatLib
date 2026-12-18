/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 10:58:50 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Dimension
public import CatLib.TensorCategory.Center.DimensionEquivalence

/-! # The short five lemma for exact sequences of finite tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {B C D : Type*}
    [Category* B] [Category* C] [Category* D] [FiniteTensorCategory k B]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F]

omit [IsAlgClosed k] in
theorem IsTensorFunctor.compose (i : B ⥤ C) (F : C ⥤ D) [i.Additive] [i.Monoidal]
    [IsTensorFunctor k i] [F.Additive] [F.Monoidal] [IsTensorFunctor k F] :
    IsTensorFunctor k (i ⋙ F) where
  exactSeq S h := IsTensorFunctor.exactSeq (k := k) (F := F) _ (IsTensorFunctor.exactSeq
    (k := k) (F := i) S h)

variable {B' C' D' : Type*} [Category* B'] [Category* C'] [Category* D']
    [FiniteTensorCategory k B'] [FiniteTensorCategory k C'] [FiniteTensorCategory k D']
    {j : B' ⥤ C'} {G : C' ⥤ D'} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    [G.Additive] [G.Monoidal] [IsTensorFunctor k G]

/-- Commutation up to natural isomorphism suffices. The two outer
equivalences force the middle tensor functor to be an equivalence. -/
theorem TensorExactSequence.short_five (s : TensorExactSequence i F)
    (t : TensorExactSequence j G) (l : B ≌ B') (m : C ⥤ C') (r : D ≌ D')
    [l.functor.Monoidal] [l.functor.Additive] [l.functor.Linear k]
    [m.Monoidal] [m.Additive] [IsTensorFunctor k m]
    [r.functor.Monoidal] [r.functor.Additive] [r.functor.Linear k]
    (left : i ⋙ m ≅ l.functor ⋙ j) (right : m ⋙ G ≅ F ⋙ r.functor) :
    m.IsEquivalence := by
  let P := subquotientImage m
  let L := subquotientImage.corestrict m
  let := subquotientImage.isMonoidal k m
  let := subquotientImage.finiteTensorCategory k m
  let := subquotientImage.isTensorFunctor_inclusion k m
  let := subquotientImage.isTensorFunctor_corestrict k m
  let := IsTensorFunctor.compose k i L
  let := IsTensorFunctor.compose k P.ι G
  let := t.full
  let : (i ⋙ L).Full := Functor.Full.of_comp_faithful_iso (G := P.ι) left
  have d : DominantBySubobjects (P.ι ⋙ G) := by
    intro Y
    obtain ⟨X,f,h⟩ := s.dominant (r.inverse.obj Y)
    exact ⟨L.obj X,(r.counitIso.app Y).inv ≫ r.functor.map f ≫ right.inv.app X,inferInstance⟩
  have v : ∀ X, tensorKernel (P.ι ⋙ G) ((i ⋙ L).obj X) := fun X =>
    (t.trivial (l.functor.obj X)).iso (G.mapIso (left.app X).symm)
  have bound := (tensorSequence_dimension k d v).1
  rw [globalFPDim_equivalence k l,← t.dimension k] at bound
  have eq := le_antisymm (IsTensorFunctor.injectiveDimension k P.ι).1 bound
  have dom := (IsTensorFunctor.canonicalImageDimension k m).2.mp eq
  apply (IsTensorFunctor.surjectiveDimension k m dom).2.mp
  rw [s.dimension k,t.dimension k,globalFPDim_equivalence k l,globalFPDim_equivalence k r]

end CatLib
