/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:56:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Creation
public import CatLib.CategoryTheory.Monoidal.Polyad.Fundamental

/-! # Exactness of the lift by interchanging reflexive coequalizers -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
variable [T.Exact]
attribute [local instance] Exact.preserves
variable (a : j ⟶ i) {X Y Z : T.Fiber j} {f g : X ⟶ Y} {p : Y ⟶ Z}

theorem map_quotient (q : ReflexiveQuotient f g p) :
    ReflexiveQuotient ((T.arrow a).map f).f ((T.arrow a).map g).f ((T.arrow a).map p).f := by
  let := q.pair
  have d := (T.underlying f g q).map (T.F a)
  let := d.epi
  let := (((T.underlying f g q).map (T.F (𝟙 j))).map (T.F a)).epi
  have eq : ((T.arrow a).map f).f ≫ ((T.arrow a).map p).f =
      ((T.arrow a).map g).f ≫ ((T.arrow a).map p).f :=
    congrArg Monad.Algebra.Hom.f (((T.arrow a).map_comp f p).symm.trans
      ((congrArg (T.arrow a).map q.condition).trans ((T.arrow a).map_comp g p)))
  refine ⟨reflexive_map (T.arrow a ⋙ (T.diag i).forget) f g,eq,
    ⟨Cofork.IsColimit.mk' _ fun c => ?_⟩⟩
  have e : (T.F a).map f.f ≫ T.π a Y ≫ c.π = (T.F a).map g.f ≫ T.π a Y ≫ c.π := by
    rw [← T.π_map_assoc,← T.π_map_assoc,c.condition]
  let u := d.desc _ e
  have t : (T.F a).map p.f ≫ u = T.π a Y ≫ c.π := d.fac _ _
  have b : (T.src a).app Z.A ≫ u = (T.F a).map Z.a ≫ u := by
    apply (cancel_epi ((T.F a).map ((T.F (𝟙 j)).map p.f))).mp
    unfold src
    erw [T.mul_nat_assoc,t,T.balance_assoc,← Category.assoc _ ((T.F a).map Z.a),
      ← Functor.map_comp,T.fiber_comm,Functor.map_comp,Category.assoc,t]
  refine ⟨(T.presentation a Z).desc u b,?_,?_⟩
  · apply (cancel_epi (T.π a Y)).mp
    erw [T.π_map_assoc,ReflexiveQuotient.fac,t]
  · intro v ev
    apply (cancel_epi (T.π a Z)).mp
    apply (cancel_epi ((T.F a).map p.f)).mp
    erw [ReflexiveQuotient.fac,t,← T.π_map_assoc,ev]

instance liftExact : T.lift.Exact where
  has := T.hasFiber
  preserves {_ _} a :=
    T.preserve_from_underlying (T.arrow a) (fun _ _ _ q => T.map_quotient a q)

variable [∀ i, MonoidalCategory (C i)] [T.Comonoidal]
variable [∀ i, TensorExact (C i)]
attribute [local instance] TensorExact.left TensorExact.right

instance fiberTensorExact (i : D) : TensorExact (T.Fiber i) where
  left X := T.preserve_from_underlying (tensorLeft X)
    (fun f g _ q => (T.underlying f g q).map (tensorLeft X.A))
  right X := T.preserve_from_underlying (tensorRight X)
    (fun f g _ q => (T.underlying f g q).map (tensorRight X.A))

/-- Theorem 2.20, including the preservation clauses. -/
theorem lift_hopf (h : T.LeftHopf ∧ T.RightHopf) :
    T.lift.Exact ∧ (∀ i, TensorExact (T.Fiber i)) ∧ T.lift.LeftHopf ∧ T.lift.RightHopf :=
  ⟨T.liftExact,T.fiberTensorExact,T.lift_leftHopf h.1,T.lift_rightHopf h.2⟩

end CatLib.Polyad
