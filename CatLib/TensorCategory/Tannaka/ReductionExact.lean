/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:34:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SuperReductionMonoidal
public import CatLib.TensorCategory.RightExactTensorFunctor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Exactness after specialization

The splitting equations for a short exact sequence involve only
composition, addition and identities. Their reduction therefore gives
a split exact sequence over the residue field, even when the original
sequence did not split.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SuperFrame.Reduction
variable {k : Type*} [Field k] {K : Type w} [Field K] [Algebra k K]
    {A C : Type*} [Category* A] [Category* C]
    [MonoidalCategory C] [Preadditive C] [SymmetricCategory C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {F : A ⥤ C}
    (D : SuperFrame.Reduction k F K) {X Y Z : A} {a b c : Bool}
variable [CharZero k] [Abelian A] [F.Additive]

/-- Specialize a splitting over the extension category. -/
def splitting (S : ShortComplex A) (s : (S.map F).Splitting) :
    (S.map D.functor).Splitting where
  r := D.act (X := S.X₂) (Y := S.X₁) s.r
  s := D.act (X := S.X₃) (Y := S.X₂) s.s
  f_r := by
    change D.act (F.map S.f) ≫ D.act (X := S.X₂) (Y := S.X₁) s.r = 𝟙 _
    rw [← D.act_comp,show F.map S.f ≫ s.r = 𝟙 _ from s.f_r,D.act_id]
  s_g := by
    change D.act (X := S.X₃) (Y := S.X₂) s.s ≫ D.act (F.map S.g) = 𝟙 _
    rw [← D.act_comp,show s.s ≫ F.map S.g = 𝟙 (F.obj S.X₃) from s.s_g,D.act_id]
  id := by
    change D.act (X := S.X₂) (Y := S.X₁) s.r ≫ D.act (F.map S.f) +
      D.act (F.map S.g) ≫ D.act (X := S.X₃) (Y := S.X₂) s.s = 𝟙 _
    rw [← D.act_comp,← D.act_comp,← D.act_add]
    exact (congrArg (D.act (X := S.X₂) (Y := S.X₂)) s.id).trans (D.act_id _)

/-- Exactness of the specialization follows from splitting all short
exact sequences after extension. -/
theorem exact (h : ∀ S : ShortComplex A, S.ShortExact → Nonempty (S.map F).Splitting) :
    PreservesFiniteLimits D.functor ∧ PreservesFiniteColimits D.functor :=
  ((Functor.exact_tfae D.functor).out 1 4).mp
    fun S hs => (D.splitting S (h S hs).some).shortExact

/-- For a tensor source the specialization is faithful as well. -/
theorem tensorFunctor [Linear k A] [MonoidalCategory A] [RightRigidCategory A]
    [MonoidalPreadditive A] [MultiringCategory k A] [Simple (𝟙_ A)] [F.Linear k] [F.Monoidal]
    (h : ∀ S : ShortComplex A, S.ShortExact → Nonempty (S.map F).Splitting) :
    IsTensorFunctor k D.functor := by
  have := (D.exact h).2
  apply isTensorFunctor_of_rightExactMonoidal_of_tensorRight k D.functor
  exact fun z => not_nontrivial_iff_subsingleton.mpr
    (ModuleCat.isZero_iff_subsingleton.mp z) (inferInstanceAs (Nontrivial K))

end SuperFrame.Reduction
end CatLib
