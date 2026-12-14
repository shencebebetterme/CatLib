module

public import CatLib.Modular.WZW.FromBalancing
public import CatLib.Models.WZW.A2LevelOne
public import CatLib.Models.WZW.Fusion
public import CatLib.Models.WZW.FibonacciMatrix

/-! # Selecting a concrete WZW model by type and level

Each entry supplies a modular category with an equivalence between
integrable weights and simple classes, representatives of those classes
and the prescribed conformal twists. Selection keeps the domain of the
concrete constructions explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- A concrete modular category together with its Dynkin-labelled
simple objects and their conformal twists. -/
structure Model (t : DynkinType) (k : ℕ) where
  C : Type 1
  [category : Category.{0} C]
  [modular : ModularTensorCategory ℂ C]
  labels : Weight t k ≃ SimpleClass C
  line : Weight t k → C
  repIso : ∀ a, (labels a).rep ≅ line a
  twist : ∀ a, (RibbonCategory.ribbon (C := C)).θ.hom.app (line a) = a.twist • 𝟙 (line a)

attribute [instance] Model.category Model.modular

namespace Model

theorem rank {t : DynkinType} {k : ℕ} (m : Model t k) :
    Nat.card (SimpleClass m.C) = Fintype.card (Weight t k) :=
  (Nat.card_congr m.labels.symm).trans Nat.card_eq_fintype_card

/-- The A1 model with its Dynkin labelling. -/
def rankOne (k : ℕ) : Model (.A 1) k where
  C := A1.Category k
  modular := A1.modular k
  labels := A1.labels k
  line := A1.line k
  repIso a := SimpleClass.repOfIso (A1.line k a)
  twist := A1.twist_casimir k

/-- The ALevelOne model with its Dynkin labelling. -/
def typeA (n : ℕ) [NeZero n] : Model (.A n (NeZero.pos n)) 1 where
  C := ALevelOne.Category n
  modular := ALevelOne.modular n
  labels := ALevelOne.labels n
  line := ALevelOne.line n
  repIso a := SimpleClass.repOfIso (ALevelOne.line n a)
  twist := ALevelOne.twist_eq_weight n

/-- The LevelZero model with its Dynkin labelling. -/
def trivial (t : DynkinType) : Model t 0 where
  C := LevelZero.Category t
  modular := LevelZero.modular t
  labels := LevelZero.labels t
  line := LevelZero.line t
  repIso a := SimpleClass.repOfIso (LevelZero.line t a)
  twist := LevelZero.twist_casimir t

/-- The E8LevelOne model with its Dynkin labelling. -/
def e8 : Model .E₈ 1 where
  C := E8LevelOne.Category
  modular := E8LevelOne.modular
  labels := E8LevelOne.labels
  line := E8LevelOne.line
  repIso a := SimpleClass.repOfIso (E8LevelOne.line a)
  twist := E8LevelOne.twist_casimir

/-- The G2LevelOne model with its Dynkin labelling. -/
def g2 : Model .G₂ 1 where
  C := G2LevelOne.Category
  modular := G2LevelOne.modular
  labels := G2LevelOne.labels
  line := G2LevelOne.line
  repIso a := SimpleClass.repOfIso (GradedVec.line ℂ (G2LevelOne.weight a))
  twist := G2LevelOne.twist_casimir

/-- The F4LevelOne model with its Dynkin labelling. -/
def f4 : Model .F₄ 1 where
  C := F4LevelOne.Category
  modular := F4LevelOne.modular
  labels := F4LevelOne.labels
  line := F4LevelOne.line
  repIso a := SimpleClass.repOfIso (GradedVec.line ℂ (F4LevelOne.weight a))
  twist := F4LevelOne.twist_casimir

section Tilting
open CategoryTheory.Limits MonoidalCategory

/-- Package the semisimplification in the same interface as the concrete
models. The linear and ribbon structures are inherited from the quotient,
and the twist on each representative descends from the ambient one. -/
def ofTilting (t : DynkinType) (k : ℕ)
    {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
    [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C}
    (d : AlcoveData r Λ) [HasFiniteBiproducts d.family.FullSubcategory] [d.family.IsMonoidal]
    (h : d.Labels) (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)
    (e : Subtype d.inside ≃ Weight t k)
    (twist : ∀ i : Subtype d.inside, r.θ.hom.app (d.T i) = (e i).twist • 𝟙 (d.T i))
    (dim : ∀ i : Subtype d.inside, (r.trace (𝟙 (d.T i))).asHom = ((e i).qdim : ℂ) • 𝟙 (𝟙_ C))
    (split : ∀ a b, TensorSplit t k r (fun c => d.T (e.symm c)) a b) : Model t k := by
  letI := modularOfBalancing t k d h hd e twist dim split
  exact {
    C := d.Quotient
    labels := simpleEquiv t k d h e
    line a := d.line h (e.symm a)
    repIso a := d.repIso h (e.symm a)
    twist a := by
      let : Finite (Subtype d.inside) := Finite.of_equiv _ e.symm
      exact d.twist_line h hd (e.symm a) a.twist
        (by simpa only [Equiv.apply_symm_apply] using twist (e.symm a)) }

end Tilting
end Model

/-- Select a concrete model. In overlapping cases the all-level
rank-one construction takes precedence. -/
def model? : (t : DynkinType) → (k : ℕ) → Option (Model t k)
  | .A 1 _, k => some (Model.rankOne k)
  | .A n h, 1 =>
    letI : NeZero n := ⟨Nat.ne_of_gt h⟩
    some (Model.typeA n)
  | .E₈, 1 => some Model.e8
  | .G₂, 1 => some Model.g2
  | .F₄, 1 => some Model.f4
  | t, 0 => some (Model.trivial t)
  | _, _ => none

/-- Select one of the implemented models by Dynkin type and level.
For example, `model (.A 2) 1` gives the pointed category with three simples. -/
def model (t : DynkinType) (k : ℕ) (h : (model? t k).isSome := by rfl) : Model t k :=
  (model? t k).get h

end CatLib.WZW
