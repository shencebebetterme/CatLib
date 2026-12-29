/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:31:56 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.AdmissibleHexagon
public import CatLib.Models.TambaraYamagami.Symbols

/-! # The eight hexagon equations in the Tambara–Yamagami basis

The object moving from left to right is the first index. All but the
three-duality-object equation have a single intermediate channel. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open Label FSymbol
set_option maxHeartbeats 800000

variable {A k : Type*} [AddCommGroup A] [DecidableEq A] [Field k]
    {χ : A → A → kˣ} {τ : k} {R : Label A → Label A → Label A → k}

/-- The allowed simple fusion channels in a Tambara–Yamagami rule. -/
abbrev allowed (a b c : Label A) : Prop := fusion a b c ≠ 0

theorem allowed_symm (a b c : Label A) (h : allowed a b c) : allowed b a c := by
  rwa [allowed,fusion_comm]

theorem supported (χ : A → A → kˣ) (τ : k) :
    FSymbol.Supported allowed (fSymbol χ τ) := by
  intro a b c d x y h
  unfold fSymbol at h
  split at h
  · assumption
  · contradiction

variable [Fintype A]

local notation "g" => Label.grp
local notation "m" => Label.duality

/-- The three letters of each row describe the three inputs, group label
or duality object. The entries are extended by zero away from allowed paths. -/
structure HexagonRows (χ : A → A → kˣ) (τ : k) (R : Label A → Label A → Label A → k) : Prop where
  ggg (a b c : A) : R (g a) (g (b+c)) (g (a+(b+c))) =
    R (g a) (g b) (g (a+b)) * R (g a) (g c) (g (a+c))
  ggm (a b : A) : R (g a) m m * χ b a = R (g a) (g b) (g (a+b)) * R (g a) m m
  gmg (a c : A) : χ a c * R (g a) m m = R (g a) m m * R (g a) (g c) (g (a+c))
  mgg (b c : A) : R m (g (b+c)) m = R m (g b) m * χ b c * R m (g c) m
  gmm (a d : A) : R (g a) (g (d-a)) (g d) = R (g a) m m * χ a d * R (g a) m m
  mgm (b z : A) : χ b (b+z) * R m m (g (b+z)) = R m (g b) m * R m m (g z)
  mmg (x c : A) : R m m (g (x+c)) * χ c (x+c) = R m m (g x) * R m (g c) m
  mmm (x z : A) :
    ∑ y, τ * (↑((χ x y)⁻¹) : k) * R m (g y) m * (τ * (↑((χ y z)⁻¹) : k)) =
      R m m (g x) * (τ * (↑((χ x z)⁻¹) : k)) * R m m (g z)

private def row (χ : A → A → kˣ) (τ : k) (R : Label A → Label A → Label A → k)
    (s t u v x z : Label A) : Prop :=
  ∑ y, fSymbol χ τ s t u v x y * R s y v * fSymbol χ τ t u s v y z =
    R s t x * fSymbol χ τ t s u v x z * R s u z

private theorem row_ggg (a b c : A) :
    row χ τ R (g a) (g b) (g c) (g (a+(b+c))) (g (a+b)) (g (a+c)) ↔
      R (g a) (g (b+c)) (g (a+(b+c))) =
        R (g a) (g b) (g (a+b)) * R (g a) (g c) (g (a+c)) := by
  unfold row
  rw [sum_eq_grp (b+c) _ (by simp [fSymbol]) (fun t h => by simp [fSymbol,h.symm])]
  simp [fSymbol,add_comm,add_left_comm]

private theorem row_ggm (a b : A) :
    row χ τ R (g a) (g b) m m (g (a+b)) m ↔
      R (g a) m m * χ b a = R (g a) (g b) (g (a+b)) * R (g a) m m := by
  unfold row
  rw [sum_eq_duality _ (fun _ => by simp [fSymbol])]
  simp [fSymbol,add_comm]

private theorem row_gmg (a c : A) :
    row χ τ R (g a) m (g c) m m (g (a+c)) ↔
      χ a c * R (g a) m m = R (g a) m m * R (g a) (g c) (g (a+c)) := by
  unfold row
  rw [sum_eq_duality _ (fun _ => by simp [fSymbol])]
  simp [fSymbol,add_comm]

private theorem row_mgg (b c : A) :
    row χ τ R m (g b) (g c) m m m ↔
      R m (g (b+c)) m = R m (g b) m * χ b c * R m (g c) m := by
  unfold row
  rw [sum_eq_grp (b+c) _ (by simp [fSymbol]) (fun t h => by simp [fSymbol,h.symm])]
  simp [fSymbol]

private theorem row_gmm (a d : A) :
    row χ τ R (g a) m m (g d) m m ↔
      R (g a) (g (d-a)) (g d) = R (g a) m m * χ a d * R (g a) m m := by
  unfold row
  rw [sum_eq_grp (d-a) _ (by simp [fSymbol]) (fun t h => by
    have ht : t + a ≠ d := fun e => h (eq_sub_of_add_eq e)
    simp [fSymbol,ht])]
  simp [fSymbol]

private theorem row_mgm (b z : A) :
    row χ τ R m (g b) m (g (b+z)) m (g z) ↔
      χ b (b+z) * R m m (g (b+z)) = R m (g b) m * R m m (g z) := by
  unfold row
  rw [sum_eq_duality _ (fun _ => by simp [fSymbol])]
  simp [fSymbol]

private theorem row_mmg (x c : A) :
    row χ τ R m m (g c) (g (x+c)) (g x) m ↔
      R m m (g (x+c)) * χ c (x+c) = R m m (g x) * R m (g c) m := by
  unfold row
  rw [sum_eq_duality _ (fun _ => by simp [fSymbol])]
  simp [fSymbol]

private theorem row_mmm (x z : A) :
    row χ τ R m m m m (g x) (g z) ↔
      ∑ y, τ * (↑((χ x y)⁻¹) : k) * R m (g y) m * (τ * (↑((χ y z)⁻¹) : k)) =
        R m m (g x) * (τ * (↑((χ x z)⁻¹) : k)) * R m m (g z) := by
  simp [row,sum_label]

theorem hexagon_iff_rows : HexagonForward (fSymbol χ τ) R ↔ HexagonRows χ τ R := by
  constructor
  · intro h
    exact ⟨fun a b c => (row_ggg a b c).mp (h ..),fun a b => (row_ggm a b).mp (h ..),
      fun a c => (row_gmg a c).mp (h ..),fun b c => (row_mgg b c).mp (h ..),
      fun a d => (row_gmm a d).mp (h ..),fun b z => (row_mgm b z).mp (h ..),
      fun x c => (row_mmg x c).mp (h ..),fun x z => (row_mmm x z).mp (h ..)⟩
  intro h
  apply HexagonForward.of_admissible (supported χ τ) allowed_symm
  intro s t u v x z h₁ h₂ h₃ h₄
  change row χ τ R s t u v x z
  cases s <;> cases t <;> cases u <;> cases x <;> cases z <;> cases v <;>
    simp [allowed] at h₁ h₂ h₃ h₄ <;> subst_vars
  · rename_i a b c
    rw [add_assoc]
    exact (row_ggg a b c).mpr (h.ggg ..)
  · exact (row_ggm ..).mpr (h.ggm ..)
  · exact (row_gmg ..).mpr (h.gmg ..)
  · exact (row_gmm ..).mpr (h.gmm ..)
  · exact (row_mgg ..).mpr (h.mgg ..)
  · exact (row_mgm ..).mpr (h.mgm ..)
  · exact (row_mmg ..).mpr (h.mmg ..)
  · exact (row_mmm ..).mpr (h.mmm ..)

end CatLib.TambaraYamagami
