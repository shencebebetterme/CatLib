/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:42:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Candidates
public import CatLib.FusionCategory.Center.IntegralRows

/-! # Restriction masses of central labels from integral characters

For an integral character of norm squared `f`, the multiplicities of its
central label have scalar product with the dimension vector equal to
the global dimension divided by `f`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {q : Record} (w : Numbered C q)
local notation "L" => SimpleClass (Center C)

theorem Numbered.integral_row [Fintype (SimpleClass C)] [Fintype L]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (z : Fin 5 → ℤ) (hn : z 0 ≠ 0) (hm : ∀ i j, z i * z j =
      ∑ k, (q.rule i j k : ℤ) * z k)
    {f : ℕ} (hf : ∑ i, z i ^ 2 = (f : ℤ)) (pos : 0 < f) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let S := centerNormalizedS p r
    ∃ b : L, vacuum b = 1 ∧ twistScalar ℂ r b = 1 ∧
      S (fusionUnitClass ℂ) b = 1 / (f : ℂ) ∧
      (∑ i, coeff b (w.e i) * q.profile.dims i) * f = q.profile.total ∧
      ∀ j : L, S b j = (↑(∑ i, (coeff j (w.e i) : ℤ) * z i) : ℂ) / f := by
  obtain ⟨b,v,t,a,d,row⟩ := exists_integral_row p hs w.weakly_integral w.e z
    (by rw [← w.unit,w.e.symm_apply_apply]; exact hn) (by rw [w.rule]; exact hm) hf pos
  refine ⟨b,v,t,a,?_,row⟩
  have mass : fusionFPDim ℂ b.rep.1 =
      ((∑ i, coeff b (w.e i) * q.profile.dims i : ℕ) : ℝ) := by
    rw [fusionFPDim_sum_simples ℂ,← w.e.sum_comp]
    simp [w.dims,coeff]
  rw [mass,w.total] at d
  exact_mod_cast (eq_div_iff (Nat.cast_ne_zero.mpr pos.ne')).mp d

end CatLib.RankFive.Integral
