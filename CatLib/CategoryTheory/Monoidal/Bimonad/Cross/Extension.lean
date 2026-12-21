/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:02:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Pair

/-! # The left adjoint of restriction by pointwise coequalizers -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] {T P : Monad C} (f : T ⟶ P)
local notation "R" => Monad.algebraFunctorOfMonadHom f

variable (h : HasPairs f)

def extObj (h : HasPairs f) (M : T.Algebra) : P.Algebra :=
  let := h M
  coequalizer (P.free.map M.a) (action f M)

def π (M : T.Algebra) : P.free.obj M.A ⟶ extObj f h M :=
  let := h M
  coequalizer.π _ _

def extEquiv (M : T.Algebra) (N : P.Algebra) :
    (extObj f h M ⟶ N) ≃ (M ⟶ (R).obj N) := by
  have := h M
  exact {
    toFun := fun g => ⟨P.adj.homEquiv _ _ (π f h M ≫ g),
      (compatible f M _).mp (coequalizer.condition_assoc _ _ _)⟩
    invFun := fun g => coequalizer.desc ((P.adj.homEquiv _ _).symm g.f)
      ((compatible f M _).mpr (by rw [Equiv.apply_symm_apply]; exact g.h))
    left_inv := by
      intro g
      apply coequalizer.hom_ext
      rw [coequalizer.π_desc,Equiv.symm_apply_apply]
      rfl
    right_inv := by
      intro g
      apply Monad.Algebra.Hom.ext
      change P.adj.homEquiv _ _ (coequalizer.π _ _ ≫ _) = g.f
      rw [coequalizer.π_desc,Equiv.apply_symm_apply] }

theorem ext_nat (M : T.Algebra) (N N' : P.Algebra) (g : N ⟶ N') (k : extObj f h M ⟶ N) :
    extEquiv f h M N' (k ≫ g) = extEquiv f h M N k ≫ (R).map g := by
  apply Monad.Algebra.Hom.ext
  exact (congrArg (P.adj.homEquiv _ _) (assoc (π f h M) k g).symm).trans
    (P.adj.homEquiv_naturality_right _ _)

def extend : T.Algebra ⥤ P.Algebra :=
  Adjunction.leftAdjointOfEquiv (extEquiv f h) (ext_nat f h)

def adj : extend f h ⊣ (R) :=
  Adjunction.adjunctionOfEquivLeft (extEquiv f h) (ext_nat f h)

variable {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ Monad.algebraFunctorOfMonadHom f)

def unitLift (M : T.Algebra) : P.free.obj M.A ⟶ L.obj M :=
  (P.adj.homEquiv _ _).symm (a.unit.app M).f

theorem unitLift_condition (M : T.Algebra) :
    P.free.map M.a ≫ unitLift f a M = action f M ≫ unitLift f a M := by
  rw [compatible,unitLift,Equiv.apply_symm_apply]
  exact (a.unit.app M).h

theorem unitLift_comp {M : T.Algebra} {N : P.Algebra} (g : L.obj M ⟶ N) :
    P.adj.homEquiv _ _ (unitLift f a M ≫ g) = (a.homEquiv M N g).f := by
  rw [P.adj.homEquiv_naturality_right,unitLift,Equiv.apply_symm_apply]
  rfl

def unitLift_colimit (M : T.Algebra) :
    IsColimit (Cofork.ofπ _ (unitLift_condition f a M)) := by
  refine Cofork.IsColimit.mk' _ fun c => ?_
  let z : M ⟶ (R).obj c.pt := ⟨P.adj.homEquiv _ _ c.π,(compatible f M _).mp c.condition⟩
  refine ⟨(a.homEquiv _ _).symm z,?_,?_⟩
  · apply (P.adj.homEquiv _ _).injective
    rw [Cofork.π_ofπ,unitLift_comp,Equiv.apply_symm_apply]
  · intro m hm
    apply (a.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply Monad.Algebra.Hom.ext
    rw [← unitLift_comp]
    exact congrArg (P.adj.homEquiv _ _) hm

include a in
theorem hasPairs_of_adj : HasPairs f :=
  fun M => HasColimit.mk ⟨_,unitLift_colimit f a M⟩

end CatLib.Bimonad.Cross
