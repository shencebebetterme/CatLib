/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:55:07 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks

/-! # Nonvanishing of scalar recouplings -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

omit S in
private theorem nz {a b c d : I} {p q : Path I M} (ha : N.leftValid a b c d p)
    (unique : ∀ y i j, N.allows b c y i → N.allows a y d j → (y,i,j) = q) :
    R.F a b c d p q ≠ 0 := by
  intro zero
  have h := R.rows a b c d p p
  rw [ite_eq_left ⟨rfl,ha⟩] at h
  refine zero_ne_one ((Finset.sum_eq_zero ?_).symm.trans h)
  rintro ⟨y,i,j⟩ _
  by_contra ne
  have v := (R.supportF _ _ _ _ _ _ (left_ne_zero_of_mul ne)).2
  simp only [Rules.rightValid,Bool.and_eq_true] at v
  exact left_ne_zero_of_mul ne ((congrArg _ (unique y i j v.1 v.2)).trans zero)

theorem ggX_ne (g h : G) : S.ggX R g h ≠ 0 := by
  apply nz R
  · simp [Rules.leftValid,S.gg,S.gx]
  intro y i j a b
  obtain ⟨rfl,rfl⟩ := (S.gx ..).mp a
  rw [((S.gx ..).mp b).2]

theorem gXg_ne (g h : G) : S.gXg R g h ≠ 0 := by
  apply nz R
  · simp [Rules.leftValid,S.xg,S.gx]
  intro y i j a b
  obtain ⟨rfl,rfl⟩ := (S.xg ..).mp a
  rw [((S.gx ..).mp b).2]

theorem gXX_ne (g h : G) : S.gXX R g h ≠ 0 := by
  apply nz R
  · simp [Rules.leftValid,S.gx,S.xxg]
  intro y i j a b
  obtain ⟨rfl,rfl⟩ := S.left_line g h _ _ b
  rw [(S.xxg ..).mp a]

theorem XXg_ne (g h : G) : S.XXg R g h ≠ 0 := by
  apply nz R
  · simp [Rules.leftValid,S.xxg,S.gg]
  intro y i j a b
  obtain ⟨rfl,rfl⟩ := (S.xg ..).mp a
  rw [(S.xxg ..).mp b]

theorem XgX_ne (g h : G) : S.XgX R g h ≠ 0 := by
  apply nz R
  · simp [Rules.leftValid,S.xxg,S.xg]
  intro y i j a b
  obtain ⟨rfl,rfl⟩ := (S.gx ..).mp a
  rw [(S.xxg ..).mp b]

theorem ggX_zero (g : G) : S.ggX R 0 g = 1 := by
  unfold ggX
  rw [zero_add,S.zero,(PentagonCoordinates.normalized R).first _ _ _ _ ((S.gx ..).mpr ⟨rfl,rfl⟩),
    ite_eq_left rfl]

theorem ggX_zero' (g : G) : S.ggX R g 0 = 1 := by
  unfold ggX
  rw [add_zero,S.zero,R.triangle _ _ _ _ ((S.gx ..).mpr ⟨rfl,rfl⟩),ite_eq_left rfl]

theorem gXX_zero (g : G) : S.gXX R 0 g = 1 := by
  unfold gXX
  rw [sub_zero,S.zero,(PentagonCoordinates.normalized R).first _ _ _ _ ((S.xxg ..).mpr rfl),
    ite_eq_left rfl]

theorem XXg_zero (g : G) : S.XXg R 0 g = 1 := by
  unfold XXg
  rw [sub_zero,S.zero,R.last_unit _ _ _ _ ((S.xxg ..).mpr rfl),ite_eq_left rfl]

theorem XgX_zero (g : G) : S.XgX R 0 g = 1 := by
  unfold XgX
  rw [S.zero,R.triangle _ _ _ _ ((S.xxg ..).mpr rfl),ite_eq_left rfl]

end CatLib.FusionMultiplicity.NearGroup
