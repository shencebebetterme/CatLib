/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:30:27 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.InductionGram
public import CatLib.TensorCategory.Equivariantization.RepLinear
public import CatLib.TensorCategory.Equivariantization.RepFullyFaithful
public import CatLib.FusionCategory.EssentialImage
public import CatLib.Models.FiniteGroupRepresentations.PointedDual

/-! # Nonlinear constituents of equivariant induction

At the tensor unit the multiplicities include the dimensions of every
simple representation of the acting group. In particular a nonabelian
group forces a repeated summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory FiniteGroupRepresentations
open scoped Classical FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable (G : Type) [Group G] [Fintype G] (C : Type*) [Category.{0} C]
    [FusionCategory ℂ C] [CategoricalGroupAction G C] [TensorGroupAction ℂ G C]

theorem repeated_unit_of_noncomm (nc : ¬ IsMulCommutative G) :
    ∃ l : SimpleClass (EquivariantObject G C), 1 < carrierMatrix ℂ (fusionUnitClass ℂ) l := by
  let : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let a := RegularRep.frame ℂ G C
  let scalar := IsTensorCategory.unit_scalars (k := ℂ) (C := C)
  let F := RegularRep.functor ℂ G C ⋙ Center.forget (EquivariantObject G C)
  by_contra! low
  apply nc
  suffices pt : IsPointedTensorCategory (C := FDRep ℂ G) from (pointed_dual_over ℂ G pt).1
  intro V hV
  let := FusionImage.simple ℂ F (a.underlyingFullyFaithful scalar) V
  let i := SimpleClass.of (F.obj V)
  let j := SimpleClass.of V
  have le : Module.finrank ℂ V ≤ 1 := by
    have iso : i.rep.obj ≅ (F.obj V).obj := (forget G C).mapIso (SimpleClass.repOfIso _)
    rw [(a.vectorEquiv scalar V).finrank_eq]
    exact le_trans (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ).symm iso.symm).finrank_eq.le (low i)
  have one : Module.finrank ℂ V = 1 := by
    have d := fusionFPDim_rep_pos ℂ j
    rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso _),fusionFPDim_eq_finrank] at d
    have p : 0 < Module.finrank ℂ V := by exact_mod_cast d
    omega
  apply IsTensorInvertible.of_iso _ (SimpleClass.repOfIso V)
  apply tensorInvertible_of_fusionFPDim_sq ℂ j
  rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso _),fusionFPDim_eq_finrank,one]
  simp

end CatLib.EquivariantObject
