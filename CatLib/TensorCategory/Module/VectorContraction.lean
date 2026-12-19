/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:32:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.ScalarEvaluation

/-! # Contraction from finite vector space valued descent -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Opposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod Classical
set_option maxHeartbeats 650000
universe l v
variable {k : Type l} [Field k] {A M N P : Type*}
    [Category* A] [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [MonoidalCategory A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N] [Abelian P] [Linear k P]
set_option backward.isDefEq.respectTransparency false
open DeligneTensorProduct ModuleInternalHom
namespace BalancedBifunctor

variable [RightRigidCategory A] (T : RightExactBalancedFunctor A M N P k)
    {m : N} {H : N → A} (t : ∀ n, ModuleInternalHom A m n (H n))
    [LocallyFinite k M] [LocallyFinite k P] [EnoughProjectives P]
    [(vectorRestriction T).IsEquivalence]

include t in
/-- Descent of finite-dimensional probes suffices for the pure tensor Hom
formula with projective first argument. -/
theorem contraction_of_vector (right : rightExactBalanced A M N M k (homPair (M := M) t))
    (x : M) [Projective x] (y : M) (n : N) :
    Function.Surjective (fun g : x ⟶ y ⊙ᵣ H n => T.obj.contract _ g (t n).eval) := by
  intro f
  let p := T.obj.toFunctor.obj (x,m)
  let Q := Projective.over p
  let a : Q ⟶ p := Projective.π p
  let K : RightExactBalancedFunctor A M N M k := ⟨_,right⟩
  let Hx := (relativeDeligneRestriction (ModuleCat.{v} k) k K).obj (projectiveHom k x)
  obtain ⟨G,⟨φ⟩⟩ := vectorRestriction.extend T Hx
    (fun b c => inferInstanceAs (FiniteDimensional k (x ⟶ b ⊙ᵣ H c)))
  let W : FiniteVectorDual k P :=
    ⟨projectiveHom k Q,fun z => inferInstanceAs (FiniteDimensional k (Q ⟶ z))⟩
  let J := relativeDeligneRestriction (ModuleCat.{v} k) k T
  let α : Hx ⟶ J.obj W.obj := ObjectProperty.homMk (scalarEvaluation T t x Q a)
  obtain ⟨β,hβ⟩ := vectorRestriction.lift T G W (φ.hom ≫ α)
  let e := (rightExactBalanced A M N (ModuleCat.{v} k) k).ι.mapIso φ
  have ev (b : M) (c : N) (v : G.obj.obj.obj (T.obj.toFunctor.obj (b,c))) :
      (β.hom.app _).hom v = a ≫ T.obj.contract _ ((e.hom.hom.app (b,c)).hom v) (t c).eval := by
    refine Eq.trans ?_ (scalarEvaluation_apply T t x Q a b c _)
    exact congrArg (fun s : J.obj G.obj ⟶ J.obj W.obj => (s.hom.hom.app (b,c)).hom v) hβ
  obtain ⟨u,hu⟩ := T.obj.contraction_identity t x
  let E := (forget.mapIso e).app (x,m)
  let w : G.obj.obj.obj p := E.inv.hom u
  have hw : (e.hom.hom.app (x,m)).hom w = u :=
    congrArg (fun s => ModuleCat.Hom.hom s u) E.inv_hom_id
  have hw' : (β.hom.app p).hom w = a := by
    refine (ev x m w).trans ?_
    rw [hw]
    exact (congrArg (a ≫ ·) hu).trans (Category.comp_id a)
  refine ⟨(e.hom.hom.app (y,n)).hom ((G.obj.obj.map f).hom w),?_⟩
  apply (cancel_epi a).mp
  refine (ev y n _).symm.trans ?_
  exact (congrArg (fun s => ModuleCat.Hom.hom s w) (β.hom.naturality f)).trans
    (congrArg (· ≫ f) hw')

end BalancedBifunctor
end CatLib
