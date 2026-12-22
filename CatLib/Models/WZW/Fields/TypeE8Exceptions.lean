/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:11:56 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE8Fields
public import CatLib.Models.WZW.Fields.TypeE8Matches
public import CatLib.Models.WZW.Fields.RealStabilizer

/-! # The exceptional stabilizers in type E₈ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "N" => E₈.shiftedLevel k
local notation "X" => adjoint hk
set_option maxRecDepth 6000
open SlTwo (realField)

theorem level_three [Fintype (SimpleClass (W .E₈ 3))] :
    (fusionBasedRingData (C := W .E₈ 3) ℂ).globalFPField = realField 11 ∧
    (fusionBasedRingData (C := W .E₈ 3) ℂ).simpleFPField = realField 11 ∧
    eigenvalueField E₈ 3 = realField 11 := by
  have lo := (field_bounds (t := E₈) (k := 3)).2.2
  have hi : eigenvalueField E₈ 3 ≤ realField 33 := real_upper
  have ha := hi.trans (real_algebraic (by decide))
  have alg : realField 11 ≤ algebraicClosure ℚ ℂ := (real_algebraic (by decide))
  have up : eigenvalueField E₈ 3 ≤ realField 11 := by
    refine galois_inclusion ha alg ?_
    intro σ h
    obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 33) σ
    rw [(fixes_real_iff (by decide : 1 < 11) (by decide : 0 < 33) (by decide) σ g)] at h
    refine fixes_signed (by decide) hi (e := 10) (fun τ r =>
      form.fixed (k := 3) τ (e := 10) r three_matches) σ g ?_
    have check : ∀ j : Fin 33, j.val.Coprime 33 →
        (j.val%11 = 1 ∨ j.val%11 + 1 = 11) →
        j.val = 1 ∨ j.val + 1 = 33 ∨ j.val = 10 ∨ j.val + 10 = 33 := by decide +kernel
    exact check a c h
  have low : realField 11 ≤ (fusionBasedRingData (C := W .E₈ 3) ℂ).simpleFPField := by
    refine galois_inclusion alg (lo.trans ha) ?_
    intro σ f
    obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 33) σ
    have p := preserves σ (k := 3) (e := a.val) g
      (fun a => f _ ((simple_le_iff _).mp le_rfl a))
    have q := p.exponents a c (by decide)
    change a.val = 1 ∨ a.val + 1 = 33 ∨ _ at q
    rw [(fixes_real_iff (by decide : 1 < 11) (by decide : 0 < 33) (by decide) σ g)]
    omega
  have eq := le_antisymm (lo.trans up) low
  exact ⟨(global_eq (by decide)).trans eq,eq,le_antisymm up (low.trans lo)⟩

theorem level_five_sup [Fintype (SimpleClass (W .E₈ 5))] :
    (fusionBasedRingData (C := W .E₈ 5) ℂ).globalFPField = (realField 5 ⊔ realField 7) ∧
    (fusionBasedRingData (C := W .E₈ 5) ℂ).simpleFPField = (realField 5 ⊔ realField 7) ∧
    eigenvalueField E₈ 5 = (realField 5 ⊔ realField 7) := by
  have lo := (field_bounds (t := E₈) (k := 5)).2.2
  have hi : eigenvalueField E₈ 5 ≤ realField 35 := real_upper
  have ha := hi.trans (real_algebraic (by decide))
  have alg : (realField 5 ⊔ realField 7) ≤ algebraicClosure ℚ ℂ := (sup_le (real_algebraic (by decide)) (real_algebraic (by decide)))
  have up : eigenvalueField E₈ 5 ≤ (realField 5 ⊔ realField 7) := by
    refine galois_inclusion ha alg ?_
    intro σ h
    obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 35) σ
    rw [fixes_sup,
      (fixes_real_iff (by decide : 1 < 5) (by decide : 0 < 35) (by decide) σ g),
      (fixes_real_iff (by decide : 1 < 7) (by decide : 0 < 35) (by decide) σ g)] at h
    refine fixes_signed (by decide) hi (e := 6) (fun τ r =>
      form.fixed (k := 5) τ (e := 6) r five_matches) σ g ?_
    omega
  have low : (realField 5 ⊔ realField 7) ≤ (fusionBasedRingData (C := W .E₈ 5) ℂ).simpleFPField := by
    refine galois_inclusion alg (lo.trans ha) ?_
    intro σ f
    obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 35) σ
    have p := preserves σ (k := 5) (e := a.val) g
      (fun a => f _ ((simple_le_iff _).mp le_rfl a))
    have q := p.exponents a c (by decide)
    change a.val = 1 ∨ a.val + 1 = 35 ∨ _ at q
    rw [fixes_sup,
      (fixes_real_iff (by decide : 1 < 5) (by decide : 0 < 35) (by decide) σ g),
      (fixes_real_iff (by decide : 1 < 7) (by decide : 0 < 35) (by decide) σ g)]
    omega
  have eq := le_antisymm (lo.trans up) low
  exact ⟨(global_eq (by decide)).trans eq,eq,le_antisymm up (low.trans lo)⟩

end CatLib.WZW.TypeE8
