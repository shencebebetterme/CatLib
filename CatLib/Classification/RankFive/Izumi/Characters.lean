/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:43:16 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Induction
public import CatLib.FusionCategory.Codegree.PositivePivot
public import CatLib.FusionCategory.Center.CharacterLabel
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # Integral characters of the equivariantized Izumi–Xu table -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Row
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

local notation "T" => table Model.izumiEquivariantization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
local notation "L" => SimpleClass (Center C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "S" => centerNormalizedS p (R)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "r" => restriction e

include h hp

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem pivotal_mass : D = (mass : ℂ) := by
  rw [← e.sum_comp,mass_eq,← extremal_global_dimension]
  simp only [hp,dimension h,Complex.ofReal_sum,Complex.ofReal_pow]

include hs

omit [Fintype (SimpleClass (Center C))] in
theorem simple_size (z : L) :
    ribbonSimpleDimension (R) z = (size (r z) : ℂ) := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,
    centerDimension_eq_pivotalDimension p _ (centerBraidingTwist_induced p),
    p.fpDim_of_simples hp,restricted_size h]

omit [Fintype (SimpleClass (Center C))] in
theorem vacuum_coordinate (z : L) :
    S (fusionUnitClass ℂ) z = ((size (r z) / mass : ℝ) : ℂ) := by
  rw [Restriction.vacuum_entry]
  dsimp only
  rw [ribbonTrace_id_eq_ribbonSimpleDimension,simple_size h p hs hp,pivotal_mass h p hp,Complex.ofReal_div]

private theorem induced (v : Fin 5 → ℤ) (f : ℕ)
    (one : v 0 ≠ 0)
    (mul : ∀ i j, v i * v j = ∑ k, (T i j k : ℤ) * v k)
    (norm : ∑ i, v i ^ 2 = f) :
    ∃ z : L, r z 0 = 1 ∧ size (r z) = mass / f ∧
      ∀ t : L, S z t = ((∑ i, (r t i : ℤ) * v i : ℤ) : ℂ) / f := by
  obtain ⟨χ,hχ⟩ := ModularDimension.character_of_table e (fun i => (v i : ℂ))
    (by rw [← unit_label h,e.symm_apply_apply]; exact_mod_cast one)
    (by intro i j; rw [h]; exact_mod_cast mul i j)
  have hv : dualCodegree χ = f := by
    rw [dualCodegree_eq_sum_normSq,← e.sum_comp]
    simp only [hχ]
    have nq (i : Fin 5) : Complex.normSq (v i : ℂ) = (v i : ℝ)^2 := by
      simp [Complex.normSq_apply,sq]
    simp only [nq]
    exact_mod_cast norm
  let z := characterLabel p hs χ
  have l : Line p z χ := SphericalCharacter.line p hs χ
  have a := (l.dimension_and_transfer hs).1
  rw [pivotal_mass h p hp,hv,p.fpDim_of_simples hp,restricted_size h] at a
  obtain ⟨_,b,c⟩ := characterLabel_spec p hs χ
  refine ⟨z,(vacuum_restriction h z).trans b,by exact_mod_cast a,fun t => ?_⟩
  rw [show S z t = _ from c t,hv,GrothendieckRing.of_eq_sum_simples ℂ,← e.sum_comp,map_sum]
  simp only [zsmul_eq_mul,map_mul,map_intCast,hχ,Int.cast_sum,Int.cast_mul,restriction,Restriction.coeff]


/-- The two labels of codegree four and the label of codegree three. -/
theorem induced_rows :
    (∃ a : L, r a 0 = 1 ∧ size (r a) = mass / 4 ∧ ∀ t : L, S a t = (left (r t) : ℂ)) ∧
    (∃ b : L, r b 0 = 1 ∧ size (r b) = mass / 4 ∧ ∀ t : L, S b t = (right (r t) : ℂ)) ∧
    (∃ c : L, r c 0 = 1 ∧ size (r c) = mass / 3 ∧
      ∀ t : L, (r t).IsSign → S c t = 1 / 3) := by
  constructor
  · obtain ⟨a,v,d,s⟩ := induced h p hs hp ![1,-1,0,1,-1] 4 (by decide) (by decide) (by decide)
    refine ⟨a,v,by simpa using d,fun t => ?_⟩
    rw [s]
    norm_num [left,weight,difference,Fin.sum_univ_five]
    ring
  constructor
  · obtain ⟨a,v,d,s⟩ := induced h p hs hp ![1,-1,0,-1,1] 4 (by decide) (by decide) (by decide)
    refine ⟨a,v,by simpa using d,fun t => ?_⟩
    rw [s]
    norm_num [right,weight,difference,Fin.sum_univ_five]
    ring
  · obtain ⟨a,v,d,s⟩ := induced h p hs hp ![1,1,-1,0,0] 3 (by decide) (by decide) (by decide)
    refine ⟨a,v,by simpa using d,fun t ht => ?_⟩
    obtain ⟨u,g,x,y,z⟩ := ht
    rw [s]
    norm_num [Fin.sum_univ_five,u,g,x,y,z]

end CatLib.RankFive.Izumi
