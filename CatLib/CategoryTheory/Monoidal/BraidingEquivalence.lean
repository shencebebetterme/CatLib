/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:20:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.BraidedComparison
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.CategoryTheory.Linear.BraidedGenerators

/-! # Bijections on braiding structures for equivalences and reversed tensor order -/

@[expose] public section
noncomputable section
namespace CatLib.BraidingTransport
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

private theorem pull_eq [b : BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Braided] :
    BraidedCategory.ofFullyFaithful F = b := by
  suffices h : (BraidedCategory.ofFullyFaithful F).braiding = b.braiding by
    generalize BraidedCategory.ofFullyFaithful F = a at *
    cases a
    cases b
    congr
  funext X Y
  apply Iso.ext
  apply F.map_injective
  simp +instances [BraidedCategory.ofFullyFaithful,BraidedCategory.ofFaithful,Functor.map_braiding]

/-- Restriction along a strong monoidal equivalence, with no quotient by autoequivalences. -/
def along (e : C ≌ D) [e.functor.Monoidal] : BraidedCategory D ≃ BraidedCategory C where
  toFun b := letI := b; BraidedCategory.ofFullyFaithful e.functor
  invFun b := letI := b; Bimonad.transported e
  left_inv b := by
    let := b
    let := BraidedCategory.ofFullyFaithful e.functor
    let : e.functor.Braided := TensorGenerators.pullBraided e.functor
    let := inverseBraided e
    exact pull_eq e.inverse
  right_inv b := by
    let := b
    let := Bimonad.transported e
    let := Bimonad.forward_braided e
    exact pull_eq e.functor

/-- Reversing tensor order reverses the arguments of the crossing. -/
def reverse (C : Type*) [Category* C] [MonoidalCategory C] :
    BraidedCategory C ≃ BraidedCategory Cᴹᵒᵖ where
  toFun b := letI := b; inferInstance
  invFun b := {
    braiding X Y := (b.braiding (mop Y) (mop X)).unmop
    braiding_naturality_right X _ _ f := congrArg Quiver.Hom.unmop
      (b.braiding_naturality_left f.mop (mop X))
    braiding_naturality_left f Z := congrArg Quiver.Hom.unmop
      (b.braiding_naturality_right (mop Z) f.mop)
    hexagon_forward X Y Z := congrArg Quiver.Hom.unmop (b.hexagon_reverse (mop Z) (mop Y) (mop X))
    hexagon_reverse X Y Z := congrArg Quiver.Hom.unmop (b.hexagon_forward (mop Z) (mop Y) (mop X)) }
  left_inv _ := rfl
  right_inv _ := rfl

end CatLib.BraidingTransport
