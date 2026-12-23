/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:28:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Preservation

/-! # The unique module structure on a universal family -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T] {J : Type*} [Category* J]
    {A B : J ⥤ T.Algebra}
local notation "U" => T.forget
local notation "δ₀" => Functor.OplaxMonoidal.δ T.toFunctor
set_option maxHeartbeats 600000

abbrev Carrier (A B : J ⥤ T.Algebra) := Universal (A ⋙ (U)) (B ⋙ (U))
variable (p : Carrier A B)
local notation "a" => fun j => Monad.Algebra.a (A.obj j)

def act : Family ((A ⋙ (U)) ⋙ T.toFunctor) (B ⋙ (U)) p.obj where
  app j := (a) j ≫ p.part.app j
  naturality i j f := by
    change T.map (A.map f).f ≫ (A.obj j).a ≫ _ = (_ ≫ _) ≫ (B.map f).f ▷ p.obj
    rw [← assoc,(A.map f).h,assoc,assoc]
    exact congrArg ((A.obj i).a ≫ ·) (p.part.naturality f)

variable [RightRigidCategory C] [RigidCategory T.Algebra]

def structureMap : T.obj p.obj ⟶ p.obj := (preserve p).desc (act p)

@[reassoc]
theorem structureMap_spec (j : J) :
    (push p.part).app j ≫ (B.obj j).A ◁ structureMap p = (A.obj j).a ≫ p.part.app j :=
  (preserve p).fac (act p) j

theorem structureMap_unique (r : T.obj p.obj ⟶ p.obj)
    (h : ∀ j, T.map (p.part.app j) ≫ (δ₀) (B.obj j).A p.obj ≫ ((B.obj j).a ⊗ₘ r) =
      (A.obj j).a ≫ p.part.app j) : r = structureMap p := by
  apply (preserve p).hom_ext
  intro j
  change (push p.part).app j ≫ (B.obj j).A ◁ r = (push p.part).app j ≫ (B.obj j).A ◁ _
  rw [structureMap_spec,← h,tensorHom_def]
  exact (assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _))

theorem structureMap_unit : T.η.app p.obj ≫ structureMap p = 𝟙 _ := by
  apply p.hom_ext
  intro j
  have t : p.part.app j ≫ (B.obj j).A ◁ T.η.app p.obj =
      T.η.app (A.obj j).A ≫ (push p.part).app j := by
    erw [push,← T.unit_naturality_assoc C (p.part.app j),rightOperator_unit]
  erw [whiskerLeft_comp,← assoc,t,assoc,structureMap_spec,← assoc,(A.obj j).unit]
  erw [whiskerLeft_id,id_comp,comp_id]

theorem structureMap_mul :
    T.μ.app p.obj ≫ structureMap p = T.map (structureMap p) ≫ structureMap p := by
  apply (preserve (preserve p)).hom_ext
  intro j
  let M := B.obj j
  let z := p.part.app j
  let r := structureMap p
  have m : T.μ.app (M.A ⊗ p.obj) ≫ (rightOperator M p.obj).f =
      T.map (rightOperator M p.obj).f ≫ (rightOperator M (T.obj p.obj)).f ≫
        M.A ◁ T.μ.app p.obj := (rightLift T M).mul _
  have e : T.map (M.A ◁ r) ≫ (rightOperator M p.obj).f =
      (rightOperator M (T.obj p.obj)).f ≫ M.A ◁ T.map r := (rightLift T M).natural _
  have h : (T.map z ≫ (rightOperator M p.obj).f) ≫ M.A ◁ r = (A.obj j).a ≫ z :=
    structureMap_spec p j
  let w := T.map (T.map z ≫ (rightOperator M p.obj).f) ≫ (rightOperator M (T.obj p.obj)).f
  have d : w ≫ M.A ◁ T.μ.app p.obj =
      T.μ.app (A.obj j).A ≫ T.map z ≫ (rightOperator M p.obj).f := by
    unfold w
    rw [T.map_comp,assoc,assoc,← m]
    exact (T.μ.naturality_assoc z (rightOperator M p.obj).f).trans rfl
  change w ≫ M.A ◁ (T.μ.app p.obj ≫ r) = w ≫ M.A ◁ (T.map r ≫ r)
  rw [whiskerLeft_comp,whiskerLeft_comp,← assoc,d,assoc,h]
  unfold w
  rw [assoc,← assoc (rightOperator M _).f,← e,assoc,← T.map_comp_assoc,h,T.map_comp,assoc,
    ← assoc (T.map z),h,← assoc,(A.obj j).assoc,assoc]

def moduleObj : T.Algebra := ⟨p.obj,structureMap p,structureMap_unit p,structureMap_mul p⟩

def modulePart : Family A B (moduleObj p) where
  app j :=
    { f := p.part.app j
      h := by
        change T.map _ ≫ (δ₀) _ _ ≫ ((B.obj j).a ⊗ₘ structureMap p) = _
        rw [tensorHom_def,← assoc ((δ₀) _ _),← assoc]
        exact structureMap_spec p j }
  naturality _ _ f := T.forget.map_injective (p.part.naturality f)

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
def down {M : T.Algebra} (q : Family A B M) : Family (A ⋙ (U)) (B ⋙ (U)) M.A where
  app j := (q.app j).f
  naturality _ _ f := congrArg T.forget.map (q.naturality f)

def moduleDesc {M : T.Algebra} (q : Family A B M) : moduleObj p ⟶ M where
  f := p.desc (down q)
  h := by
    let f := p.desc (down q)
    apply (preserve p).hom_ext
    intro j
    let L := B.obj j
    have e : p.part.app j ≫ L.A ◁ f = (q.app j).f := p.fac _ j
    have n : T.map (L.A ◁ f) ≫ (rightOperator L M.A).f =
        (rightOperator L p.obj).f ≫ L.A ◁ T.map f := (rightLift T L).natural _
    change (push p.part).app j ≫ L.A ◁ (T.map f ≫ M.a) =
      (push p.part).app j ≫ L.A ◁ (structureMap p ≫ f)
    erw [whiskerLeft_comp,whiskerLeft_comp,structureMap_spec_assoc,e,push,assoc,
      ← assoc (rightOperator L _).f,← n,assoc,← T.map_comp_assoc,e]
    have eq := (q.app j).h
    change T.map (q.app j).f ≫ ((δ₀) _ _ ≫ (L.a ⊗ₘ M.a)) = _ at eq
    rw [tensorHom_def] at eq
    exact (congrArg (T.map (q.app j).f ≫ ·) (assoc _ _ _)).trans eq

def lift : Universal A B where
  obj := moduleObj p
  part := modulePart p
  bij N := by
    constructor
    · intro f g h
      apply T.forget.map_injective
      apply p.hom_ext
      intro j
      exact congrArg (fun z : Family A B N => (z.app j).f) h
    · intro q
      refine ⟨moduleDesc p q,?_⟩
      ext j
      exact p.fac (down q) j

end Pair
end CatLib.HopfDouble
