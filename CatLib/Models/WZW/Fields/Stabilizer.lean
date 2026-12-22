/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:11:56 +08:00
-/
module

public import CatLib.Models.WZW.Fields.ColumnAction
public import CatLib.Modular.WZW.CharacterSeparation
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Reading fields from the stabilizers of character columns -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k

def FixesField (K : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ) := ∀ x ∈ K, σ x = x

def fixedBy (σ : ℂ ≃+* ℂ) : IntermediateField ℚ ℂ where
  carrier := {x | σ x = x}
  zero_mem' := map_zero _
  one_mem' := map_one _
  add_mem' := fun {a b} ha hb => (map_add _ _ _).trans (congrArg₂ _ ha hb)
  mul_mem' := fun {a b} ha hb => (map_mul _ _ _).trans (congrArg₂ _ ha hb)
  inv_mem' := fun {a} ha => (map_inv₀ _ _).trans (congrArg _ ha)
  algebraMap_mem' := fun x => by simp

/-- The subfield of the full cyclotomic field fixed by the indicated power. -/
def powerField (m e : ℕ) : IntermediateField ℚ ℂ :=
  cyclotomic m ⊓ ⨅ σ : ℂ ≃+* ℂ, ⨅ (_ : σ (zeta m) = zeta m ^ e), fixedBy σ

theorem powerField_mem {m e : ℕ} {x : ℂ} : x ∈ powerField m e ↔ x ∈ cyclotomic m ∧
    ∀ σ : ℂ ≃+* ℂ, σ (zeta m) = zeta m ^ e → σ x = x := by
  rw [powerField,IntermediateField.mem_inf]
  change _ ∧ x ∈ (↑(⨅ σ : ℂ ≃+* ℂ, ⨅ (_ : σ (zeta m) = zeta m ^ e), fixedBy σ) : Set ℂ) ↔ _
  simp only [IntermediateField.coe_iInf,Set.mem_iInter]
  rfl

theorem powerField_ne {m e : ℕ} (h : 1 < e) (l : e < m) (c : e.Coprime m) :
    powerField m e ≠ cyclotomic m := by
  have pos : 0 < m := by omega
  have prim : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp _ pos.ne'
  obtain ⟨σ,g⟩ := CyclotomicProjection.power_automorphism pos c.symm
  intro eq
  have mem : zeta m ∈ powerField m e := eq.symm ▸ (mem_adjoin_simple_self ℚ (zeta m) :
    zeta m ∈ cyclotomic m)
  have p := g _ prim.pow_eq_one
  have v := (powerField_mem.mp mem).2 σ.toRingEquiv p
  exact h.ne' (prim.pow_inj l (by omega : 1 < m) (p.symm.trans (v.trans (pow_one _).symm)))

theorem power_exists {m : ℕ} (hm : 0 < m) (σ : ℂ ≃+* ℂ) :
    ∃ e : Fin m, e.val.Coprime m ∧ σ (zeta m) = zeta m ^ e.val := by
  let : NeZero m := ⟨hm.ne'⟩
  have p : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  obtain ⟨e,l,c,g⟩ := p.isPrimitiveRoot_iff.mp (p.map_of_injective σ.injective)
  exact ⟨⟨e,l⟩,c,g.symm⟩

theorem powerField_eq {m e : ℕ} (hm : 0 < m) {K : IntermediateField ℚ ℂ}
    (le : K ≤ cyclotomic m) (fixed : ∀ σ : ℂ ≃+* ℂ, σ (zeta m) = zeta m ^ e → FixesField K σ)
    (only : ∀ σ : ℂ ≃+* ℂ, FixesField K σ → ∀ j : Fin m, j.val.Coprime m →
      σ (zeta m) = zeta m ^ j.val → j.val = 1 ∨ j.val = e) :
    K = powerField m e := by
  have ha : cyclotomic m ≤ algebraicClosure ℚ ℂ :=
    adjoin_simple_le_iff.mpr (zeta_algebraic hm)
  refine le_antisymm (fun x hx => powerField_mem.mpr ⟨le hx,fun σ h => fixed σ h x hx⟩) ?_
  intro x hx
  obtain ⟨mem,g⟩ := powerField_mem.mp hx
  apply mem_of_fixed_complex K (le.trans ha) (ha mem)
  intro σ fix
  obtain ⟨j,c,p⟩ := power_exists hm σ
  rcases only σ fix j c p with a|a
  · rw [a,pow_one] at p
    exact cyclotomic_agree σ (RingEquiv.refl ℂ) p mem
  exact g σ (by rwa [← a])

namespace ScaledForm
variable (A : ScaledForm t d)

/-- A Weyl word identifying the transformed torus point with the column at c. -/
def Matches (e : ℕ) (b c : Weight t k) :=
  ∃ w : List (I), ∀ i, e * A.column b i ≡
    w.foldl (reflect t) (A.column c) i [ZMOD ((d*κ : ℕ) : ℤ)]

theorem fixed (σ : ℂ ≃+* ℂ) {e : ℕ} (g : σ (zeta (d*κ)) = zeta (d*κ) ^ e)
    (h : ∀ b : Weight t k, A.Matches e b b) : FixesField (eigenvalueField t k) σ := by
  change eigenvalueField t k ≤ fixedBy σ
  refine (eigenvalueField_le_iff _).mpr fun a b => ?_
  obtain ⟨w,hw⟩ := h b
  exact A.action σ g b b w hw a

theorem moved (σ : ℂ ≃+* ℂ) {e : ℕ} (g : σ (zeta (d*κ)) = zeta (d*κ) ^ e)
    {b c : Weight t k} (h : A.Matches e b c) (ne : b ≠ c) :
    ¬ FixesField (eigenvalueField t k) σ := by
  intro fix
  obtain ⟨w,hw⟩ := h
  apply ne
  apply Weight.actualCharacter_separates
  intro a
  rw [a.actualCharacter_eq b (t.characters a),a.actualCharacter_eq c (t.characters a),
    ← A.action σ g b c w hw a]
  exact (fix _ ((eigenvalueField_le_iff _).mp le_rfl _ _)).symm

end ScaledForm
end CatLib.WZW
