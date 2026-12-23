/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:18:38 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Along
public import CatLib.TensorCategory.Equivariantization.OrbitMonad
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Equivariantization over the original target -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor.Equivariantization
open CategoryTheory MonoidalCategory MonoidallyIsomorphic CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section
variable {C D A B E : Type*} [Category* C] [Category* D] [Category* A] [Category* B] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalCategory E] {F : C ⥤ D} {K : D ⥤ E} {J : C ⥤ B} {U : A ⥤ D} {V : B ⥤ E}
    [F.Monoidal] [K.Monoidal] [J.Monoidal] [U.Monoidal] [V.Monoidal] [K.IsEquivalence]

theorem cancel_square (e : A ≌ B) [e.functor.Monoidal]
    (p : MonoidallyIsomorphic (J ⋙ V) (F ⋙ K))
    (q : MonoidallyIsomorphic (e.functor ⋙ V) (U ⋙ K)) :
    letI := e.inverseMonoidal
    MonoidallyIsomorphic F ((J ⋙ e.inverse) ⋙ U) := by
  let := e.inverseMonoidal
  have t : MonoidallyIsomorphic (e.inverse ⋙ U ⋙ K) V :=
    (q.symm.whiskerLeft _).trans ((assoc _ _ _).symm.trans
      (((counit e).whiskerRight V).trans
        ⟨V.leftUnitor,inferInstanceAs V.leftUnitor.hom.IsMonoidal⟩))
  apply MonoidallyIsomorphic.cancel K
  exact p.symm.trans ((t.symm.whiskerLeft J).trans ((assoc _ _ _).symm.trans
    (assoc _ _ _).symm))

end

universe v
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D} [F.Monoidal] {G : Type} [Group G]

/-- Any equivalence of arrows to a forgetful functor gives a monoidal
triangle with the action on D itself and the original group. -/
theorem over_target (h : Equivariantization k F G) :
    ∃ (_ : CategoricalGroupAction G D) (_ : TensorGroupAction k G D)
      (J : C ⥤ EquivariantObject G D) (_ : J.Monoidal),
      J.IsEquivalence ∧ J.Linear k ∧
      MonoidallyIsomorphic F (J ⋙ EquivariantObject.forget G D) := by
  obtain ⟨E,cat,tens,act,lin,J,K,j,l,ej,lj,ek,lk,p,hp⟩ := h
  let e := K.asEquivalence
  let : e.functor.Monoidal := l
  let : e.functor.Linear k := lk
  let := alongEquivalence G e
  let := tensorAlong G e k
  obtain ⟨H,mH,hH,lH,q,hq⟩ := CategoricalGroupAction.lift G e k
  let b := H.asEquivalence
  let : b.functor.Monoidal := mH
  let : b.functor.Linear k := lH
  let := b.inverseMonoidal
  let : b.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k b
  exact ⟨inferInstance,inferInstance,J ⋙ b.inverse,inferInstance,inferInstance,inferInstance,
    cancel_square (K := K) (J := J) (V := EquivariantObject.forget G E)
      b ⟨p,hp⟩ ⟨q,hq⟩⟩

end CatLib.TensorFunctor.Equivariantization
