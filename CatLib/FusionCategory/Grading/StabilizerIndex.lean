/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:35:05 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IsotypicIndex
public import CatLib.FusionCategory.Grading.PrimeComplement

/-! # Divisibility from a connected étale algebra supported on the stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) k
attribute [local instance] fusionCategory
local notation "oneLabel" => fusionUnitClass (C := C) k
local notation "γ" => fusionUniversalGrading k C
local notation "D" => FusionGrading.neutralClasses (fusionUniversalGrading k C)
local notation "U" => fusionUniversalGradingGroup k C
attribute [local instance] Abelian.hasFiniteBiproducts

theorem tensor_stabilizer_isotypic (i : I) {A : C} (h : (leftStabilizer k i.rep).property A) :
    simpleSupport {i} (i.rep ⊗ A) := by
  rintro l ⟨f,hf⟩
  have p := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨f,hf⟩
  change 0 < Module.finrank k (l.rep ⟶ (tensorLeft i.rep).obj A) at p
  rw [hom_finrank_map_eq_sum_simples k] at p
  obtain ⟨j,_,pj⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp p
  obtain ⟨_,⟨e⟩⟩ := h j (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right pj))
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_left pj)
  let t := β_ i.rep j.rep ≪≫ e
  have n : u ≫ t.hom ≠ 0 := fun z => hu ((cancel_mono t.hom).mp (z.trans zero_comp.symm))
  let := isIso_of_hom_simple n
  change l = i
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso (u ≫ t.hom)⟩

include nil in
theorem prime_square_of_stabilizer (i : I) {A : C} [MonObj A]
    (et : IsConnectedEtaleAlgebraObject k A) (st : (leftStabilizer k i.rep).property A)
    {p : ℕ} (hp : p.Prime) (size : fusionFPDim k A = p) :
    ∃ n : ℕ, fusionFPDim k i.rep ^ 2 = ((p ^ 2 * n : ℕ) : ℝ) := by
  let := et.1.1
  let := RightModules.rigid k A et.1.2
  let := RightModules.fusion k A et
  let F := (rightModuleMonad A).free
  exact prime_square_dvd_of_isotypic k F (rightModuleMonad A).adj hp
    (fun M => (RightModules.fpDim_carrier k A et M).trans (by rw [size]))
    i (tensor_stabilizer_isotypic i st) nil.weaklyIntegral

include nil in
theorem prime_le_stabilizer [CharZero k] (Q : Sub) (prime : Q.natOrder.Prime)
    {g i : I} (mem : Q.mem g) (inv : IsTensorInvertible g.rep)
    (ne : g ≠ oneLabel) (fix : translate k g i = i) :
    Q ≤ leftStabilizer k i.rep := by
  let T := Q ⊓ leftStabilizer k i.rep
  have h : T.mem g := by
    refine ⟨mem,inv,(invertible_occurs_dual_iff k inv i).mp ?_⟩
    rw [← (B).occurs_right_dual g i i]
    simpa only [fix] using translate_occurs k g i
  have d := (Nat.dvd_prime prime).mp (natOrder_dvd nil (inf_le_left : T ≤ Q))
  have e := d.resolve_left fun one => ne (show (trivial k).mem g from
    (natOrder_one nil T).mp one ▸ h)
  exact inf_eq_left.mp ((inf_le_left : T ≤ Q).eq_or_lt.resolve_right
    fun lt => (natOrder_strictMono nil lt).ne e)

end CatLib.ClosedSimpleClasses
