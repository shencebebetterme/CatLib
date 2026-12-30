/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:34:31 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.WeylBasis
public import CatLib.FusionCategory.NearGroup.Normalization

/-! # Simultaneous scalar and Weyl normalization -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

theorem normalized_gXg :
    S.gXg (S.normalized R) = S.gXg R := by
  funext a b
  have t := R.scalarGauge_entry (S.scale R) (ℓ a) X (ℓ b) X (X,u,u) (X,u,u)
  change S.gXg (S.normalized R) a b * _ = _ * S.gXg R a b at t
  rw [S.scale_gx,S.scale_xg,mul_one,one_mul,mul_comm (S.gXg ..)] at t
  exact mul_left_cancel₀ (mul_ne_zero (S.XXg_ne R b b) (S.gXX_ne R b b)) t

theorem normalized_vacuum :
    S.cross (S.normalized R) 0 0 = S.cross R 0 0 := by
  have t := R.scalarGauge_entry (S.scale R) X X X X (ℓ 0,u,u) (ℓ 0,u,u)
  change S.cross (S.normalized R) 0 0 * _ = _ * S.cross R 0 0 at t
  simpa only [S.scale_gx,S.scale_xg,S.scale_xxg,S.XXg_zero,S.gXX_zero,inv_one,
    one_mul,mul_one] using t

variable [Fintype G] {D : Type} [Fintype D]

/-- Put both actions in standard form and normalize all exterior
scalars by one vertex gauge. -/
theorem exists_normalized_weyl (coord : G × D ≃ M) (vac : S.cross R 0 0 ≠ 0)
    {ε : ℂ} (sign : ε ^ 2 = 1)
    (mass : (Fintype.card G : ℂ) * S.cross R 0 0 ^ 2 +
      ε * (Fintype.card M : ℂ) * S.cross R 0 0 = 1)
    (irr : ∀ z : ℚ, ε * S.cross R 0 0 ≠ (z : ℂ)) :
    ∃ U : N.VertexGauge ℂ, S.WeylForm (U • R) coord ∧
      S.gXg (U • R) = S.gXg R ∧ S.cross (U • R) 0 0 = S.cross R 0 0 := by
  have h := S.normalized_normal R
  rw [← S.normalized_vacuum R] at vac mass irr
  obtain ⟨A,a⟩ := h.exists_weyl coord (h.nondegenerate vac sign mass irr)
  refine ⟨S.basisChange A * N.scalarGauge (S.scale R),?_⟩
  rw [mul_smul,← normalized]
  exact ⟨a,funext fun i => funext fun j => by rw [S.basis_gXg,S.normalized_gXg],
    by rw [S.basis_cross,S.normalized_vacuum]⟩

end CatLib.FusionMultiplicity.NearGroup
