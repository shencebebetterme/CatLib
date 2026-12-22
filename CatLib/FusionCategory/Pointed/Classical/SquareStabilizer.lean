/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:39:58 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.SquareOrbit

/-! # The canonical stabilizer acts freely on the four Klein points -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup CategoryTheory FusionCenter TwistedGradedVec TwistedGradedVec.SubgroupDatum
open TwistedGradedVec.Grassmannian DoubleTriple ScalarCocycle
open scoped IsMulCommutative Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
local notation "D" => DihedralGroup 4
local notation "τ" => translation (1 : ZMod 4)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k (DihedralGroup 4)))
local notation "S₀" => canonicalCopy (𝕜 := k) (DihedralGroup 4)
local notation "h₀" => trivialTwist k (DihedralGroup 4)
local notation "O" => representationOrbit (𝕜 := k) (DihedralGroup 4)
local notation "S" => MulAction.stabilizer (A) (Subtype.val (S₀))
local notation "R" => rotations 4

omit [Field k] [IsAlgClosed k] [CharZero k] in
theorem preserves_even_inner (p : MulAut (D))
    (h : ∀ x, x ∈ evenKlein ↔ p x ∈ evenKlein) : outer (D) p = 1 := by
  refine (outer_cases p).resolve_right fun e => ?_
  have n : outer (D) (p*(τ)⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
  obtain ⟨g,f⟩ := (outer_eq_one _).mp n
  have a := (h (sr 0)).mp (by rw [even_mem]; decide)
  rw [mul_inv_eq_iff_eq_mul.mp f,MulAut.mul_apply,MulAut.conj_apply] at a
  have b := (show evenKlein.Normal from inferInstance).conj_mem _ a g⁻¹
  rw [inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at b
  change sr (1 : ZMod 4) ∈ evenKlein at b
  rw [even_mem] at b
  exact absurd b (by decide)

theorem square_free {s : O} (e : label s = diagonal kˣ evenKlein)
    (u : A) (m : u ∈ S) (h : u • s = s) : u=1 := by
  obtain ⟨p,j,rfl⟩ := (mem_stabilizer_iff_parameters _).mp m
  have t := induce p j s
  rw [h,e] at t
  apply (inductionClass_eq_one_iff _ _).mpr
  refine ⟨(outer_eq_one _).mp (preserves_even_inner p t.1),?_⟩
  apply (detects_pair k (n := 2) 0).trivial
  have f : (1 : kˣ) = ratio j (sr 0) (r 2) * 1 := t.2 _
    (show sr 0 ∈ evenKlein by rw [even_mem]; decide) _
    (show r 2 ∈ evenKlein by rw [even_mem]; decide)
  exact div_eq_one.mp ((mul_one _).symm.trans f.symm)

end CatLib.Dihedral