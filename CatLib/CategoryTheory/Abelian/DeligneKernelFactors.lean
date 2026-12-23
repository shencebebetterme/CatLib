/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:14:22 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneKernel
public import CatLib.CategoryTheory.Abelian.DeligneProjectiveCovers
public import CatLib.TensorCategory.GrothendieckBasis

/-! # Composition factors of a represented kernel in a Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe v l
variable {k : Type l} [Field k] [IsAlgClosed k] {C D E : Type*} [Category.{v} C]
  [Category.{v} D] [Category.{v} E] [Abelian C] [Abelian D] [Abelian E]
  [Linear k C] [Linear k D] [Linear k E]
  [FiniteAbelianCategory k C] [FiniteAbelianCategory k D] [FiniteAbelianCategory k E]

variable (k) in
theorem SimpleProjectiveCovers.class_apply (P : SimpleProjectiveCovers C) (X : C) (i : SimpleClass C) :
    objectGrothendieckClass k X i = (P.multiplicity k i X : ℤ) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  rw [objectGrothendieckClass_eq k s,← P.count_factors k s]
  induction s with
  | zero => simp [ObjectCompositionSeries.toGrothendieckGroup, ObjectCompositionSeries.factors]
  | snoc S ex simple prev ih =>
    by_cases h : SimpleClass.of S.X₃ = i
    · simp [ObjectCompositionSeries.factors, h, ih, add_comm]
    · simp [ObjectCompositionSeries.factors, Ne.symm h, ih]

namespace DeligneTensorProduct.HomKernel
variable {T : DeligneTensorProduct.{v,max (v+1) l} k C D E}
  {A : E} {V : Dᵒᵖ ⥤ C} (h : T.HomKernel A V)
  (P : SimpleProjectiveCovers C) (Q : SimpleProjectiveCovers D)
include h

include P in
/-- At an exterior simple, compute a composition multiplicity in the kernel
by evaluating the represented functor at a projective cover. -/
theorem class_apply (p : SimpleClass C × SimpleClass D) :
    objectGrothendieckClass k A (T.exteriorSimpleEquiv p) =
      objectGrothendieckClass k (V.obj (op (Q.obj p.2))) p.1 := by
  let R := SimpleProjectiveCovers.choose k E
  rw [R.class_apply k,P.class_apply k]
  exact congrArg Nat.cast (((Linear.homCongr k (T.exteriorProjectiveCoverIso P Q R p)
    (Iso.refl A)).trans (h.equiv _ _)).finrank_eq)

theorem class_sum [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] :
    objectGrothendieckClass k A =
      ∑ p : SimpleClass C × SimpleClass D, objectGrothendieckClass k (V.obj (op (Q.obj p.2))) p.1 •
        objectGrothendieckClass k (T.tensor.obj.obj (p.1.rep,p.2.rep)) := by
  have w (p : SimpleClass C × SimpleClass D) :
      objectGrothendieckClass k (T.tensor.obj.obj (p.1.rep,p.2.rep)) =
        Finsupp.single (T.exteriorSimpleEquiv p) 1 := by
    rw [← objectGrothendieckClass_iso k (T.exteriorSimpleRepIso p),
      objectGrothendieckClass_simple,SimpleClass.of_rep]
  ext i
  obtain ⟨p,rfl⟩ := T.exteriorSimpleEquiv.surjective i
  rw [h.class_apply (SimpleProjectiveCovers.choose k C) Q]
  simp [w,Finsupp.finsetSum_apply,Finsupp.single_apply]

end DeligneTensorProduct.HomKernel
end CatLib
