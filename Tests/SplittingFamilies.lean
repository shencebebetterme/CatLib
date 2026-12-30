/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:04:17 +08:00
-/
import CatLib.FusionCategory.Unitarity.Spherical.SmallModel

/-! # Splitting families and transport of ribbon data -/

open CatLib CatLib.FusionCategory CategoryTheory

section
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    {ι κ : Type*} {s : ι → C} (h : IsSplittingFamily k s)
    (F : C ⥤ D) [F.Additive] [F.Linear k]

example [F.Full] [F.Faithful] (e : κ ≃ ι)
    (dense : ∀ Y : D, ∃ X, Nonempty (Retract Y (F.obj X))) :
    IsSplittingFamily k (fun j => F.obj (s (e j))) :=
  (h.reindex e).map_of_retracts F dense

example [F.IsEquivalence] : IsSplittingFamily k (F.obj ∘ s) :=
  h.map_of_isEquivalence F

end

section
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
    [IsFusionCategory k C]

example : ∃ (n : ℕ) (T : @Functor (GradedVect.SmallModel.{u} k (Fin n))
    GradedVect.SmallModel.category.{u, v, w} C _),
    T.IsEquivalence ∧ ∃ (_ : T.Additive), T.Linear k :=
  exists_smallModel_functor (k := k)

end

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [RightRigidCategory C] [RightRigidCategory D] [RibbonStructure C] [RibbonStructure D]

noncomputable example {F : C ⥤ D} [F.Monoidal] (h : IsRibbonFunctor F) : F.Braided :=
  h.braided

end

#print axioms IsSplittingFamily.reindex
#print axioms IsSplittingFamily.map_of_retracts
#print axioms IsSplittingFamily.map_of_isEquivalence
#print axioms exists_fin_splittingFamily_of_simple
#print axioms exists_smallModel_functor
#print axioms exists_smallModel_of_equivalence
#print axioms exists_smallModel_isUnitary
