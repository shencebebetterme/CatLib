/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:15:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionAlong
public import CatLib.FusionCategory.Finiteness.ModuleComparison
public import CatLib.TensorCategory.Equivariantization.TensorComparisons

/-! # Transporting tensor group actions along a tensor equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory MonoidalLeftAction EquivariantObject
open Functor LinearAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (G : Type*) [Group G] {D E : Type*} [Category* D] [Category* E]
    [CategoricalGroupAction G E] (e : D ≌ E)

abbrev alongEquivalence : CategoricalGroupAction G D :=
  LinearAction.along (Discrete G) e

def comparison : letI := alongEquivalence G e; ModuleEquivalence (Discrete G) D E := by
  let := alongEquivalence G e
  let T := curriedActionMop (Discrete G) E ⋙ conjugate e.symm
  let p : curriedActionMop (Discrete G) E ⋙ conjugate e.symm ≅
      curriedActionMop (Discrete G) D := Iso.refl T
  let : p.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 T))
  exact ofComparison e.symm p

variable [MonoidalCategory D] [MonoidalCategory E] [MonoidalGroupAction G E]
    [e.functor.Monoidal]

local notation "F" => e.functor
local notation "R" => e.inverse

@[instance_reducible] def monoidalAlong :
    letI := alongEquivalence G e
    MonoidalGroupAction G D := by
  let := alongEquivalence G e
  let := e.inverseMonoidal
  letI (g : G) : (act D g).Monoidal := (inferInstance : ((F ⋙ act E g) ⋙ R).Monoidal)
  let : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  let : e.unitIso.hom.IsMonoidal := inferInstanceAs e.unit.IsMonoidal
  refine { mul_monoidal := fun g h => ?_, one_monoidal := ?_ }
  · let A := act E h
    let B := act E g
    let P := F ⋙ A
    let z := (Functor.associator P (R) (F)).hom ≫ whiskerLeft P e.counitIso.hom ≫
      P.rightUnitor.hom
    let y := (Functor.associator (P ⋙ R) (F) B).inv ≫ whiskerRight z B ≫
      (Functor.associator (F) A B).hom ≫ whiskerLeft F (mulIso E g h).hom
    let x := (Functor.associator (P ⋙ R) (F ⋙ B) (R)).inv ≫ whiskerRight y (R)
    have eq : (mulIso D g h).hom = x := by
      ext X
      change e.inverse.map (B.map (e.counitIso.hom.app (P.obj X))) ≫
        e.inverse.map ((mulIso E g h).hom.app (e.functor.obj X)) = 𝟙 _ ≫
          e.inverse.map (𝟙 _ ≫ B.map (𝟙 _ ≫ e.counitIso.hom.app (P.obj X) ≫ 𝟙 _) ≫
            𝟙 _ ≫ (mulIso E g h).hom.app (e.functor.obj X))
      simp only [Category.id_comp,Category.comp_id,Functor.map_comp]
    rw [eq]
    let : z.IsMonoidal := by unfold z; infer_instance
    let : y.IsMonoidal := by unfold y; infer_instance
    exact (show x.IsMonoidal by unfold x; infer_instance)
  · let x := whiskerRight (whiskerLeft F (oneIso G E).hom ≫ (F).rightUnitor.hom) (R) ≫
      e.unitIso.inv
    have eq : (oneIso G D).hom = x := by
      ext X
      change e.inverse.map ((oneIso G E).hom.app (e.functor.obj X)) ≫ e.unitIso.inv.app X =
        e.inverse.map ((oneIso G E).hom.app (e.functor.obj X) ≫ 𝟙 _) ≫ _
      rw [Category.comp_id]
    rw [eq]
    exact (show x.IsMonoidal by unfold x; infer_instance)

theorem along_lineator (g : G) :
    letI := alongEquivalence G e
    letI := monoidalAlong G e
    letI : e.functor.LeftLinear (Discrete G) := (comparison G e).linear
    (lineatorIso e.functor g).hom.IsMonoidal := by
  let := alongEquivalence G e
  let := monoidalAlong G e
  let : e.functor.LeftLinear (Discrete G) := (comparison G e).linear
  let := e.inverseMonoidal
  let : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  let A := F ⋙ act E g
  let z := A.rightUnitor.inv ≫ whiskerLeft A e.counitIso.inv ≫
    (Functor.associator A (R) (F)).inv
  have eq : (lineatorIso e.functor g).hom = z := by
    ext X
    change e.counitIso.inv.app (A.obj X) ≫ e.functor.map (𝟙 _) =
      𝟙 _ ≫ e.counitIso.inv.app (A.obj X) ≫ 𝟙 _
    simp
  rw [eq]
  exact (show z.IsMonoidal by unfold z; infer_instance)

variable (k : Type*) [Field k] [Abelian D] [Abelian E] [Linear k D] [Linear k E]
    [e.functor.Linear k] [∀ g : G, (act E g).Linear k]

@[instance_reducible] def tensorAlong :
    letI := alongEquivalence G e
    TensorGroupAction k G D := by
  let := alongEquivalence G e
  let : e.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k e
  exact { toMonoidalGroupAction := monoidalAlong G e
          linear := fun g => inferInstanceAs (((F ⋙ act E g) ⋙ R).Linear k) }

/-- Pullback of a linear tensor action together with the equivalence of
equivariantizations and its monoidal comparison over the base. -/
theorem lift :
    letI := alongEquivalence G e
    letI := tensorAlong G e k
    ∃ (J : EquivariantObject G D ⥤ EquivariantObject G E) (_ : J.Monoidal),
      J.IsEquivalence ∧ J.Linear k ∧ ∃ p : J ⋙ EquivariantObject.forget G E ≅
        EquivariantObject.forget G D ⋙ e.functor, p.hom.IsMonoidal := by
  let := alongEquivalence G e
  let := tensorAlong G e k
  let M := comparison G e
  let : M.toFunctor.Monoidal := (inferInstance : e.functor.Monoidal)
  let : M.toFunctor.Linear k := (inferInstance : e.functor.Linear k)
  let J := mapFunctor M.toModuleFunctor
  let : J.Monoidal := mapFunctorMonoidal M.toModuleFunctor (along_lineator G e)
  let p : J ⋙ EquivariantObject.forget G E ≅ EquivariantObject.forget G D ⋙ e.functor :=
    Iso.refl _
  refine ⟨J,inferInstance,inferInstanceAs (mapEquivalence M).functor.IsEquivalence,?_,p,?_⟩
  · exact inferInstanceAs ((mapFunctor M.toModuleFunctor).Linear k)
  · constructor
    · change (𝟙 _ ≫ _) ≫ 𝟙 _ = _ ≫ e.functor.map (𝟙 _)
      rw [Category.id_comp,Category.comp_id,e.functor.map_id,Category.comp_id]
      rfl
    · intro X Y
      change (𝟙 _ ≫ _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ e.functor.map (𝟙 _)
      rw [Category.id_comp,Category.comp_id,id_tensorHom_id,Category.id_comp,e.functor.map_id,
        Category.comp_id]
      rfl

end CatLib.CategoricalGroupAction
