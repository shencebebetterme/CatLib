/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:30:20 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.RegularTransport
public import CatLib.Models.GradedVec.Twist.ScalarAutoequivalence

/-! # The regular bundle detects the kernel of induction -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {𝕜 : Type} [Field 𝕜]
variable {G : Type} [Group G] [Fintype G]
local notation "h₀" => trivialTwist 𝕜 G
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
open Functor.LaxMonoidal ScalarCocycle
variable (p q : MulAut G) (j l : scalarCocycles G 𝕜ˣ)
open RegularTransport
local notation "U" => Center.forget (Untwisted 𝕜 G)
local notation "R" => bundle (𝕜 := 𝕜) G
local notation "P" => scalarAuto p j
namespace KernelTest

variable (i : Center.forget (Untwisted 𝕜 G) ⋙ scalarAuto p j ≅ Center.forget (Untwisted 𝕜 G))

def delta (G : Type) [Group G] : G → 𝕜 := fun x => if x = 1 then 1 else 0

def coeff (a : G) : G → 𝕜 := (i.hom.app (R)).hom.app ⟨a⟩ (delta (𝕜 := 𝕜) G)

theorem coeff_ne_zero (a : G) : coeff p j i a ≠ 0 := by
  intro e
  have t := congrArg (fun f : (P).obj (R).1 ⟶ (P).obj (R).1 =>
    f.hom.app ⟨a⟩ (delta (𝕜 := 𝕜) G)) (i.hom_inv_id_app (R))
  change (i.inv.app (R)).hom.app ⟨a⟩ (coeff p j i a) = delta G at t
  rw [e,map_zero] at t
  exact zero_ne_one (α := 𝕜) ((congrFun t 1).trans (by simp [delta]))

theorem support (a x : G) (nz : coeff p j i a x ≠ 0) : x⁻¹*a*x = p a := by
  have t := congrArg (fun f : (P).obj (R).1 ⟶ (R).1 =>
    f.hom.app ⟨a⟩ (delta (𝕜 := 𝕜) G)) (i.hom.naturality (projection (p a)))
  change (i.hom.app (R)).hom.app ⟨a⟩ (mask (p a) (p a) (delta (𝕜 := 𝕜) G)) =
    mask (p a) a (coeff p j i a) at t
  have eq : mask (p a) (p a) (delta (𝕜 := 𝕜) G) = delta G := by
    funext y
    by_cases hy : y = 1 <;> simp [mask,delta,hy]
  rw [eq] at t
  by_contra ne
  exact nz ((congrFun t x).trans (ite_eq_right ne))

variable [i.hom.IsMonoidal]

include i in
theorem coeff_mul (a b : G) :
    (j.val a b : 𝕜) • coeff p j i (a*b) = coeff p j i a * coeff p j i b := by
  let X := (R).1
  have t := NatTrans.IsMonoidal.tensor_assoc (τ := i.hom) (R) (R) ((U).map multiply)
  rw [← i.hom.naturality] at t
  change (μ (P) X X ≫ (P).map (𝟙 _)) ≫ (P).map (multiply (𝕜 := 𝕜) (G := G)).f ≫ i.hom.app (R) =
    (i.hom.app (R) ⊗ₘ i.hom.app (R)) ≫ 𝟙 _ ≫ (multiply (𝕜 := 𝕜) (G := G)).f at t
  rw [(P).map_id,Category.comp_id,Category.id_comp] at t
  let D := reindexDiagram p.toEquiv (diagram (𝕜 := 𝕜) G)
  let z := pureTensor D D (rfl : a*b = a*b) (delta (𝕜 := 𝕜) G) (delta (𝕜 := 𝕜) G)
  have w := congrArg (fun f : (P).obj X ⊗ (P).obj X ⟶ X => f.hom.app ⟨a*b⟩ z) t
  change (i.hom.app (R)).hom.app ⟨a*b⟩ (((P).map (multiply (𝕜 := 𝕜) (G := G)).f).hom.app ⟨a*b⟩
      ((μ (P) X X).hom.app ⟨a*b⟩ z)) =
    (multiply (𝕜 := 𝕜) (G := G)).f.hom.app ⟨a*b⟩ ((i.hom.app (R) ⊗ₘ i.hom.app (R)).hom.app ⟨a*b⟩ z) at w
  erw [scalarAuto_tensor p j X X (rfl : a*b=a*b) (delta (𝕜 := 𝕜) G) (delta (𝕜 := 𝕜) G),
    tensor_pure (i.hom.app (R)) (i.hom.app (R)) (a := a) (b := b) (delta (𝕜 := 𝕜) G) (delta (𝕜 := 𝕜) G),
    map_smul,map_smul,scalarAuto_map p j (multiply (𝕜 := 𝕜) (G := G)).f,multiply_apply,multiply_apply] at w
  have idemp : delta (𝕜 := 𝕜) G * delta G = delta G := by
    funext x; by_cases hx : x = 1 <;> simp [delta,hx]
  rw [idemp] at w
  exact w

include i in
theorem necessary : (∃ x : G, p = MulAut.conj x) ∧ classes G 𝕜ˣ j = 1 := by
  obtain ⟨x,nz⟩ := Function.ne_iff.mp (coeff_ne_zero p j i 1)
  have h (a b : G) : (j.val a b : 𝕜) * coeff p j i (a*b) x =
      coeff p j i a x * coeff p j i b x := congrFun (coeff_mul p j i a b) x
  have pos (a : G) : coeff p j i a x ≠ 0 := by
    intro e
    have w := h a a⁻¹
    rw [mul_inv_cancel,e,zero_mul] at w
    exact (mul_ne_zero (j.val a a⁻¹).ne_zero nz) w
  refine ⟨⟨x⁻¹,?_⟩,(classes_one_iff j).mpr
    ⟨fun a => Units.mk0 _ (pos a),fun a b => Units.ext (h a b)⟩⟩
  ext a
  simpa using (support p j i a x (pos a)).symm

end KernelTest
end CatLib.TwistedGradedVec
