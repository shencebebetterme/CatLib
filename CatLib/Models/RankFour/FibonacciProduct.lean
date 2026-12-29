/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:27:59 +08:00
-/
module

public import CatLib.Models.Fibonacci.Unitary
public import CatLib.Models.GradedHilbert.UnitaryModular
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.FusionCategory.FusionChannels.Product
public import CatLib.FusionCategory.FusionChannels.RecouplingTable
public import CatLib.Models.RankFour.Membership
public import CatLib.Models.RankTwo.Realizations

/-! # A pseudo-unitary realization of the Fibonacci-product row of Table 1

The labels are pairs of Fibonacci labels. Both the modulus of the vacuum
coefficient and the ribbon dimension factor, giving a positive spherical
dimension on each of the four homogeneous lines.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.FibonacciProduct
open CategoryTheory CategoryTheory.MonoidalCategory
open Fibonacci (Label)
open Fibonacci.Label
set_option backward.isDefEq.respectTransparency false

abbrev channels := Fibonacci.channels.prod Fibonacci.channels
abbrev recoupling := Fibonacci.recoupling.prod Fibonacci.recoupling
abbrev Category := recoupling.Space

def exchange (a b c : Label × Label) : ℂ := Fibonacci.R a.1 b.1 c.1 * Fibonacci.R a.2 b.2 c.2
def twist (a : Label × Label) : ℂˣ := Fibonacci.twist a.1 * Fibonacci.twist a.2

theorem symmetry (a b c) : channels.allows a b c=channels.allows b a c := by
  simp only [channels,FusionChannels.prod,Fibonacci.channels_symmetric a.1 b.1 c.1,Fibonacci.channels_symmetric a.2 b.2 c.2]

instance : RigidCategory Category := recoupling.rigid
  (fun a => by rcases a with ⟨a,b⟩; cases a <;> cases b <;> rfl)
  (fun a => mul_ne_zero (Fibonacci.F_vacuum_ne_zero a.1) (Fibonacci.F_vacuum_ne_zero a.2))

instance : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

instance : BraidedCategory Category := by
  apply recoupling.braided symmetry exchange
  · intro a b c h
    have parts := Bool.and_eq_true_iff.mp h
    exact mul_ne_zero (Fibonacci.R_ne_zero _ _ _ parts.1) (Fibonacci.R_ne_zero _ _ _ parts.2)
  · intro a b c d i j
    dsimp only [recoupling,FusionChannels.Recoupling.prod,exchange,Fibonacci.recoupling]
    rw [FusionChannels.split_three (Fibonacci.F _ _ _ _ _) (fun l => Fibonacci.R _ l _) (fun l => Fibonacci.F _ _ _ _ l _)
      (Fibonacci.F _ _ _ _ _) (fun l => Fibonacci.R _ l _) (fun l => Fibonacci.F _ _ _ _ l _),
      Fibonacci.hexagon_forward,Fibonacci.hexagon_forward]
    ring
  · intro a b c d i j
    dsimp only [recoupling,FusionChannels.Recoupling.prod,exchange,Fibonacci.recoupling]
    rw [FusionChannels.split_three (fun l => Fibonacci.F _ _ _ _ l _) (fun l => Fibonacci.R l _ _) (Fibonacci.F _ _ _ _ _)
      (fun l => Fibonacci.F _ _ _ _ l _) (fun l => Fibonacci.R l _ _) (Fibonacci.F _ _ _ _ _),
      Fibonacci.hexagon_reverse,Fibonacci.hexagon_reverse]
    ring

theorem crossing (X Y : Category) : (β_ X Y).hom=channels.crossingHom exchange X Y := rfl

theorem balancing (a b c) (h : channels.allows a b c) :
    (twist c:ℂ)=(twist a:ℂ)*(twist b:ℂ)*exchange a b c*exchange b a c := by
  have parts := Bool.and_eq_true_iff.mp h
  simp only [twist,exchange,Units.val_mul,Fibonacci.balancing _ _ _ parts.1,Fibonacci.balancing _ _ _ parts.2]
  ring

theorem dual_twist (a b) (h : channels.allows a b channels.unit) : twist a=twist b := by
  have parts := Bool.and_eq_true_iff.mp h
  rw [twist,twist,Fibonacci.twist_dual _ _ parts.1,Fibonacci.twist_dual _ _ parts.2]

/-- The componentwise Fibonacci ribbon on the product category. -/
def ribbon : RibbonStructure Category := recoupling.ribbon exchange twist crossing symmetry balancing dual_twist

/-- The dimensions are the products of the positive dimensions of the two factors. -/
theorem pseudoUnitary : IsPseudoUnitary Category := by
  let dim (a : Label × Label) := Fibonacci.dimension a.1 * Fibonacci.dimension a.2
  have positive (a) : ∃ d : ℝ, 0<d ∧ dim a=(d:ℂ) := by
    obtain ⟨x,hx,xv⟩ := Fibonacci.dimension_positive a.1
    obtain ⟨y,hy,yv⟩ := Fibonacci.dimension_positive a.2
    exact ⟨x*y,mul_pos hx hy,by simp [dim,xv,yv]⟩
  have traceLine (a) : (ribbon.trace (𝟙 (show Category from GradedVec.line ℂ a))).asHom=dim a • 𝟙 (𝟙_ Category) := by
    apply recoupling.ribbon_trace_line_of_vacuum exchange twist crossing symmetry balancing dual_twist
    · rcases a with ⟨a,b⟩; cases a <;> cases b <;> rfl
    · change (_*_) * (Fibonacci.F _ _ _ _ vacuum vacuum * Fibonacci.F _ _ _ _ vacuum vacuum)=1
      rw [mul_mul_mul_comm,Fibonacci.dimension_mul_F,Fibonacci.dimension_mul_F,one_mul]
    · change (_*_) * (Fibonacci.R _ _ vacuum * Fibonacci.R _ _ vacuum)=1
      rw [mul_mul_mul_comm,Fibonacci.twist_mul_R,Fibonacci.twist_mul_R,one_mul]
  apply ribbon.toBraidingTwist.toPivotal.isPseudoUnitary_of_positive ribbon.isSpherical
  intro i
  obtain ⟨d,hd,eq⟩ := GradedHilbert.Recoupled.positive_trace_of_lines recoupling ribbon dim positive traceLine i.rep
  refine ⟨d,hd,Eq.trans ?_ eq⟩
  apply congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=Category)).symm
  exact End.ext ((ribbon.toBraidingTwist.toPivotal.leftTrace_id i.rep).symm.trans (ribbon.leftTrace_eq_trace (𝟙 i.rep)))

def labels : Fin 4 ≃ Label × Label :=
  ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm.trans (Equiv.prodComm _ _)).trans
    (RankTwo.fibonacciLabels.prodCongr RankTwo.fibonacciLabels)

def indices : Fin 4 ≃ SimpleClass Category := labels.trans (GradedVec.simpleClassEquiv ℂ)

/-- The identity, the two Fibonacci generators and their product give the
numbering of the Fibonacci-square based ring in Table 1. -/
theorem table : categoryTable ℂ indices = Model.fibonacciSquared.table := by
  rw [indices,recoupling_categoryTable recoupling labels]
  exact funext₃ (by decide +kernel)

theorem represents [Fintype (SimpleClass Category)] : Model.fibonacciSquared.Represents Category := by
  apply (Model.fibonacciSquared.represents_iff (C:=Category) indices).mpr
  rw [table]
  exact ⟨Equiv.refl _,fun _ _ _ => rfl⟩

end CatLib.RankFour.FibonacciProduct
