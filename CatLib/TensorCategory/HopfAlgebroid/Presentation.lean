/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:48:59 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Exact

/-! # Recovering a finite algebra with its restriction functor -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
open scoped ModuleCat
open CategoryTheory.Functor
variable (k R A : Type u) [Field k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]

/-- The specified comparison identifies the underlying vector space functor. -/
structure Presentation where
  U : FGModuleCat.{u} A ⥤ FiniteBimodule k R
  i : moduleFiber k A ≅ U ⋙ vector k R

variable [FiniteDimensional k R] [IsNoetherianRing R]

/-- The module equivalence is over bimodules, so the multiplication and
comonoidal structure of the induced monad are both retained. -/
def Induced (T : Monad (FiniteBimodule k R)) [IsBimonad T]
    [T.toFunctor.Additive] [T.toFunctor.Linear k] [MonoidalCategory (FGModuleCat.{u} A)]
    (p : Presentation k R A) [p.U.Monoidal] : Prop :=
  ∃ (e : FGModuleCat.{u} A ≌ T.Algebra) (_ : e.functor.Monoidal)
    (i : p.U ≅ e.functor ⋙ T.forget), e.functor.Linear k ∧ i.hom.IsMonoidal

variable {k R A}
    {C : Type v} [Category.{u} C] [FiniteTensorCategory k C]
    {T : Monad (FiniteBimodule k R)} [IsBimonad T]
    [T.toFunctor.Additive] [T.toFunctor.Linear k] [T.toFunctor.IsLeftAdjoint]
    (e : C ≌ T.Algebra) [e.functor.Linear k] [e.functor.Monoidal]

omit [IsBimonad T] [e.functor.Monoidal] in
theorem forget_model :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
      (H : C ≌ FGModuleCat.{u} A), H.functor.Linear k ∧
        Nonempty (H.functor ⋙ moduleFiber k A ≅ (e.functor ⋙ T.forget) ⋙ vector k R) := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := finiteAbelian_fgModuleCat k R
  let := ProjectiveEvaluation.abelian k (FGModuleCat.{u} R) (FGModuleCat.{u} R)
  have : HasFiniteColimits (FiniteBimodule k R) :=
    ⟨fun _ => CategoryTheory.Adjunction.hasColimitsOfShape_of_equivalence
      (FiniteEilenbergWatts.evaluationEquivalence k R).inverse⟩
  have : PreservesFiniteColimits T.forget := ⟨fun _ _ _ => inferInstance⟩
  exact algebra_model k R (e.functor ⋙ T.forget)

def present (H : C ≌ FGModuleCat.{u} A)
    (i : H.functor ⋙ moduleFiber k A ≅ (e.functor ⋙ T.forget) ⋙ vector k R) :
    Presentation k R A where
  U := (H.symm.trans e).functor ⋙ T.forget
  i := isoWhiskerRight H.counitIso.symm (moduleFiber k A) ≪≫ isoWhiskerLeft H.inverse i

include e in
theorem presentation :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
      (_ : MonoidalCategory (FGModuleCat.{u} A)) (p : Presentation k R A) (_ : p.U.Monoidal),
      Induced k R A T p ∧
        ∃ E : C ≌ FGModuleCat.{u} A, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨A,ra,ka,fa,H,h,⟨i⟩⟩ := forget_model e
  let := Monoidal.transport H
  let : H.functor.Monoidal := (inferInstance : (Monoidal.equivalenceTransported H).functor.Monoidal)
  let : H.symm.functor.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported H).symm.functor.Monoidal)
  let : H.symm.functor.Linear k := inferInstanceAs (H.inverse.Linear k)
  let j := H.symm.trans e
  let : j.functor.Monoidal := inferInstanceAs (H.symm.functor ⋙ e.functor).Monoidal
  let : j.functor.Linear k := inferInstanceAs ((H.symm.functor ⋙ e.functor).Linear k)
  exact ⟨A,ra,ka,fa,inferInstance,present e H i,
    (inferInstance : (j.functor ⋙ T.forget).Monoidal),
    ⟨j,inferInstance,Iso.refl _,inferInstance,inferInstanceAs
      (NatTrans.IsMonoidal (𝟙 (j.functor ⋙ T.forget)))⟩,H,h,⟨inferInstance⟩⟩

end CatLib.HopfAlgebroid
