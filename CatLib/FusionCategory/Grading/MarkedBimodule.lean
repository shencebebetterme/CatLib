/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:18:30 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentEquivariance
public import CatLib.TensorCategory.Module.BalancedInterchange
public import CatLib.TensorCategory.Module.PairChangeInverse

/-! # Promoting a marked map to a balanced product equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.MarkedMap
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.LaxLeftLinear TensorReassociation
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B}
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}
    (p : MarkedMap a b)
local notation "totalF" => total p

open BalancedBifunctor Functor.Monoidal
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear

/-- The first-variable slice at a preimage of the neutral unit is faithful. -/
theorem faithfulSlice (g : G) :
    ∃ n : (P.piece 1).carrier,
      ((Q.product g 1).tensor.obj.first ((p.F 1).obj n)).Faithful := by
  have h : (P.homogeneousGrading a.val).grade (𝟙_ a.pieces) = 1 :=
    (a.property.1.neutralTensor a.identityCorrection).neutral (𝟙_ B)
  obtain ⟨n,⟨i⟩⟩ := (P.presentation a.val).exhaustive 1 (𝟙_ a.pieces) h
  let z := (p.F 1).obj n
  let y : b.pieces := (Q.tag 1).obj z
  let e : y ≅ 𝟙_ b.pieces := (totalF).mapIso i ≪≫ (εIso (totalF)).symm
  let d : tensorRight y ≅ 𝟭 b.pieces := (tensoringRight b.pieces).mapIso e ≪≫ rightUnitorNatIso _
  let : (tensorRight y).Faithful := Functor.Faithful.of_iso d.symm
  refine ⟨n,⟨fun {m m'} {f f'} t => (Q.tag g).map_injective ((tensorRight y).map_injective ?_)⟩⟩
  change (Q.comparisons b.val).reassociation.right ((Q.tag g).map f) ((Q.tag 1).obj z) =
    (Q.comparisons b.val).reassociation.right ((Q.tag g).map f') ((Q.tag 1).obj z)
  rw [Q.tag_right,Q.tag_right]
  exact congrArg (Q.tag (g*1)).map t

def lift (g h : G) : LiftRight (P.product g h).tensor.obj (Q.product g h).tensor.obj
    (p.F g) (p.F h) (p.F (g*h)) where
  i := p.j.i g h
  t := p.r g
  natural := p.r_natural g
  balance := fun m T n => p.balance g h T m n

def bimodule (g : G) : BimoduleFunctor B B (P.piece g).carrier (Q.piece g).carrier :=
  letI := (p.faithfulSlice g).choose_spec
  (p.lift g 1).bimodule (P.product g 1).outer (Q.product g 1).outer
    (p.left g 1) (p.faithfulSlice g).choose

def equivalence (g : G) : BimoduleCategoryEquivalence B B (P.piece g).carrier (Q.piece g).carrier :=
  letI : (p.bimodule g).toFunctor.IsEquivalence := p.equiv g
  (p.bimodule g).asEquivalence

def pair (g h : G) : PairChange (P.product g h).outer (Q.product g h).outer
    (p.bimodule g) (p.bimodule h) (p.bimodule (g*h)) :=
  PairChange.ofInverse _ _ _ _ _ (p.j.i g h) (p.left g h) (p.right g h)
    (fun m T n => p.balance g h T m n)

/-- Upgrade the same functors and tensorators without changing their components. -/
def productIso : P.ProductIso Q where
  J := p.equivalence
  i g h := (p.pair g h).i
  linear g h := (p.pair g h).linear

/-- The upgrade fixes the underlying product comparison. -/
@[simp] theorem forget_productIso : p.productIso.toProductMap = p.j := rfl

theorem intertwines : p.productIso.Intertwines a.val b.val := by
  change p.productIso.toProductMap.Intertwines a.val b.val
  rw [p.forget_productIso]
  exact p.w

end CatLib.PicardMultiplication.MarkedMap
