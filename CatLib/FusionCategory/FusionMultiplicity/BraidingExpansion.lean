/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:27:24 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingPaths

/-! # Evaluating the hexagons on homogeneous vectors

The two refinements of each crossing are expanded in a common output
tree basis. The coefficient formulas are valid with arbitrary
multiplicities and over any field.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels
set_option backward.isDefEq.respectTransparency false
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
namespace CrossingMatrix
set_option maxHeartbeats 1000000
variable (A : N.Recoupling k) (R : N.CrossingMatrix k)
    (X Y Z : GradedVec k I) (a b c d : I)

section Forward
variable (e : I) (i : N.Slot a b e) (j : N.Slot e c d)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c)

theorem forward_outer :
    component (assocHom A X Y Z ≫ map R X (N.tensor Y Z) ≫ assocHom A Y Z X) d
      (N.pure _ Z e c d j (N.pure X Y a b e i x y) z) =
      ∑ g : I, ∑ n : N.Slot c a g, ∑ o : N.Slot b g d,
        (∑ f : I, ∑ u : N.Slot b c f, ∑ v : N.Slot a f d, ∑ m : N.Slot f a d,
          A.F a b c d (e,i,j) (f,u,v) * R a f d v m * A.F b c a d (f,u,m) (g,n,o)) •
          N.pure Y _ b g d o y (N.pure Z X c a g n z x) := by
  simp only [component_comp,A.forward_slots,map_pure,map_sum,map_smul,Finset.smul_sum,
    smul_smul,← mul_assoc]
  simp_rw [collect (fun g (n : N.Slot c a g) (o : N.Slot b g d) =>
    N.pure Y _ b g d o y (N.pure Z X c a g n z x))]

theorem forward_inner :
    component (N.tensorHom (map R X Y) (𝟙 Z) ≫ assocHom A Y X Z ≫
      N.tensorHom (𝟙 Y) (map R X Z)) d (N.pure _ Z e c d j (N.pure X Y a b e i x y) z) =
      ∑ g : I, ∑ n : N.Slot c a g, ∑ o : N.Slot b g d,
        (∑ p : N.Slot b a e, ∑ q : N.Slot a c g,
          R a b e i p * A.F b a c d (e,p,j) (g,q,o) * R a c g q n) •
          N.pure Y _ b g d o y (N.pure Z X c a g n z x) := by
  simp only [component_comp,tensorHom_pure,component_id,A.forward_slots,map_pure,
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,smul_smul,← mul_assoc]
  simp_rw [inner_collect (fun g (n : N.Slot c a g) (o : N.Slot b g d) =>
    N.pure Y _ b g d o y (N.pure Z X c a g n z x)),
    collect (fun g (n : N.Slot c a g) (o : N.Slot b g d) =>
    N.pure Y _ b g d o y (N.pure Z X c a g n z x))]

end Forward

section Reverse
variable (f : I) (u : N.Slot b c f) (v : N.Slot a f d)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c)

theorem reverse_outer :
    component (assocInv A X Y Z ≫ map R (N.tensor X Y) Z ≫ assocInv A Z X Y) d
      (N.pure X _ a f d v x (N.pure Y Z b c f u y z)) =
      ∑ g : I, ∑ n : N.Slot c a g, ∑ o : N.Slot g b d,
        (∑ e : I, ∑ i : N.Slot a b e, ∑ j : N.Slot e c d, ∑ m : N.Slot c e d,
          A.G a b c d (e,i,j) (f,u,v) * R e c d j m * A.G c a b d (g,n,o) (e,i,m)) •
          N.pure _ Y g b d o (N.pure Z X c a g n z x) y := by
  simp only [component_comp,A.reverse_slots,map_pure,map_sum,map_smul,Finset.smul_sum,
    smul_smul,← mul_assoc]
  simp_rw [collect (fun g (n : N.Slot c a g) (o : N.Slot g b d) =>
    N.pure _ Y g b d o (N.pure Z X c a g n z x) y)]

theorem reverse_inner :
    component (N.tensorHom (𝟙 X) (map R Y Z) ≫ assocInv A X Z Y ≫
      N.tensorHom (map R X Z) (𝟙 Y)) d (N.pure X _ a f d v x (N.pure Y Z b c f u y z)) =
      ∑ g : I, ∑ n : N.Slot c a g, ∑ o : N.Slot g b d,
        (∑ p : N.Slot c b f, ∑ q : N.Slot a c g,
          R b c f u p * A.G a c b d (g,q,o) (f,p,v) * R a c g q n) •
          N.pure _ Y g b d o (N.pure Z X c a g n z x) y := by
  simp only [component_comp,tensorHom_pure,component_id,A.reverse_slots,map_pure,
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,smul_smul,← mul_assoc]
  simp_rw [inner_collect (fun g (n : N.Slot c a g) (o : N.Slot g b d) =>
    N.pure _ Y g b d o (N.pure Z X c a g n z x) y),
    collect (fun g (n : N.Slot c a g) (o : N.Slot g b d) =>
    N.pure _ Y g b d o (N.pure Z X c a g n z x) y)]

end Reverse

end CrossingMatrix
end CatLib.FusionMultiplicity.Rules
