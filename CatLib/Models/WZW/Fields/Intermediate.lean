/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:50:39 +08:00
-/
module

public import CatLib.Models.WZW.Fields.RealExponent

/-! # Intermediate fields in a single quadratic step -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

open SlTwo (realField)

/-- A quadratic or trivial interval of algebraic fields. -/
def NoMiddle (K L : IntermediateField ℚ ℂ) : Prop :=
  ∀ M : IntermediateField ℚ ℂ, K ≤ M → M ≤ L → M = K ∨ M = L

namespace NoMiddle
variable {K L : IntermediateField ℚ ℂ}

theorem refl (K : IntermediateField ℚ ℂ) : NoMiddle K K :=
  fun _ a b => Or.inl (le_antisymm b a)

theorem of_le (h : L ≤ K) : NoMiddle K L :=
  fun _ a b => Or.inl (le_antisymm (b.trans h) a)

/-- Two automorphisms fixing K which move the same square root agree
on the field it generates over K. -/
theorem of_square (alg : L ≤ algebraicClosure ℚ ℂ) (x : ℂ) (sq : x^2 ∈ K)
    (le : L ≤ K ⊔ ℚ⟮x⟯) : NoMiddle K L := by
  intro M km ml
  by_cases small : M ≤ K
  · exact Or.inl (le_antisymm small km)
  have ka := (km.trans ml).trans alg
  have ma := ml.trans alg
  obtain ⟨y,ym,yk⟩ := Set.not_subset.mp (show ¬(M : Set ℂ) ⊆ K from small)
  have moving : ∃ σ : ℂ ≃+* ℂ, FixesField K σ ∧ σ y ≠ y := by
    by_contra! h
    exact yk (mem_of_fixed_complex K ka (ma ym) (fun σ hσ => h σ hσ))
  obtain ⟨σ,f,m⟩ := moving
  have fixed (τ : ℂ ≃+* ℂ) (h : FixesField K τ) (u : τ x = x) : FixesField L τ :=
    show L ≤ fixedBy τ from le.trans (sup_le h (adjoin_simple_le_iff.mpr u))
  have sign (τ : ℂ ≃+* ℂ) (h : FixesField K τ) : τ x = x ∨ τ x = -x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow τ x 2).symm.trans (h _ sq))
  have a := (sign σ f).resolve_left (fun u => m (fixed σ f u _ (ml ym)))
  right
  refine le_antisymm ml (galois_inclusion alg ma ?_)
  intro τ t
  have g : FixesField K τ := fun _ h => t _ (km h)
  rcases sign τ g with b|b
  · exact fixed τ g b
  have r : FixesField K (σ.trans τ.symm) := by
    intro z hz
    change τ.symm (σ z) = z
    rw [f z hz,τ.symm_apply_eq,g z hz]
  have s : (σ.trans τ.symm) x = x := τ.symm_apply_eq.mpr (a.trans b.symm)
  have e : τ.symm (σ y) = y := fixed _ r s _ (ml ym)
  exact False.elim (m ((τ.symm_apply_eq.mp e).trans (t _ ym)))

theorem simple (alg : L ≤ algebraicClosure ℚ ℂ) {x : ℂ} (sq : x^2 ∈ K)
    (le : L ≤ ℚ⟮x⟯) : NoMiddle K L := of_square alg x sq (le.trans le_sup_right)

theorem double (m : ℕ) (hm : 0 < m) : NoMiddle (realField m) (realField (2*m)) := by
  let x := Real.cos (2*Real.pi/(↑(2*m : ℕ) : ℝ))
  refine simple (real_algebraic (by omega)) (x := (x : ℂ)) ?_ le_rfl
  have a : (Real.cos (2*Real.pi/m) : ℂ) ∈ realField m := mem_adjoin_simple_self ℚ _
  have eq : (x : ℂ)^2 = ((Real.cos (2*Real.pi/m) : ℂ)+1)/2 := by
    have h := Real.cos_two_mul (2*Real.pi/(↑(2*m : ℕ) : ℝ))
    rw [show 2*(2*Real.pi/(↑(2*m : ℕ) : ℝ)) = 2*Real.pi/m by push_cast; field_simp] at h
    rw [h]
    unfold x
    push_cast
    ring
  rw [eq]
  exact IntermediateField.div_mem _ (add_mem a (one_mem _)) (by norm_num)

end NoMiddle
end CatLib.WZW
