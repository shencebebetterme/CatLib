/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassFunctor
public import CatLib.TensorCategory.TensorPower
public import CatLib.CategoryTheory.Semisimple.TensorClass
/-
The rank of the Drinfeld centre of a pre-modular category.
-/
public import CatLib.TensorCategory.CentralizerModular
public import CatLib.TensorCategory.RankBound
public import CatLib.TensorCategory.SimpleClassSubcategory
public import CatLib.Models.GradedVec.Scalar.SuperModels
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section
open CatLib
/-! # The rank of the Drinfeld centre of a pre-modular category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v₁ v₂ u u₁ u₂

namespace CatLib.TensorCategory

section FullyFaithful

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [AdmitsLocallyFinite k C]
  [HasSimpleBiproducts C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [AdmitsLocallyFinite k D]
  [HasSimpleBiproducts D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- The chosen representative of a class of simple objects of the target of a fully faithful
linear functor lies in the essential image of the functor exactly when the class is the image
of a class of simple objects of the source. -/
theorem _root_.CatLib.SimpleClass.essImage_out_iff (a : SimpleClass D) :
    F.essImage a.rep ↔ ∃ c : SimpleClass C, SimpleClass.map F (fun X _ => simple_map_of_full k F X) c = a := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    have hFX : Simple (F.obj X) := Simple.of_iso e
    let := AdmitsLocallyFinite.toAbelian k D
    have hX : Simple X := (HasSimpleBiproducts.decompose X).simple_of_obj F hFX
    obtain ⟨i⟩ := SimpleClass.rep_iso X
    let j := SimpleClass.repMapIso F (fun X _ => simple_map_of_full k F X) (SimpleClass.of X)
    exact ⟨SimpleClass.of X, SimpleClass.eq_of_nonempty_rep_iso ⟨j ≪≫ F.mapIso i ≪≫ e⟩⟩
  · rintro ⟨c, rfl⟩
    let j := SimpleClass.repMapIso F (fun X _ => simple_map_of_full k F X) c
    exact ⟨c.rep, ⟨j.symm⟩⟩

end FullyFaithful

end CatLib.TensorCategory
