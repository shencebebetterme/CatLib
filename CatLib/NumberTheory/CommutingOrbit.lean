/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:15:53 +08:00
-/
module

public import CatLib.NumberTheory.KroneckerWeber
public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.FieldTheory.Normal.Closure

/-! # Recognizing cyclotomic integers by commuting complex automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false

/-- Commutativity on just the given element implies commutativity on
its entire Galois orbit. -/
def CommutingOrbit (x : ℂ) : Prop := ∀ σ τ : ℂ ≃+* ℂ, σ (τ x) = τ (σ x)

namespace CommutingOrbit
variable {x y : ℂ}

theorem mul (h : CommutingOrbit x) (g : CommutingOrbit y) : CommutingOrbit (x*y) := by
  intro σ τ
  simp only [map_mul,h σ τ,g σ τ]

theorem conjugate (h : CommutingOrbit x) (ρ : ℂ ≃+* ℂ) : CommutingOrbit (ρ x) := by
  intro σ τ
  calc
    _ = ρ (σ (τ x)) := h (τ.trans σ) ρ
    _ = ρ (τ (σ x)) := congrArg ρ (h σ τ)
    _ = τ (σ (ρ x)) := h ρ (σ.trans τ)

theorem of_square (h : ∀ σ : ℂ ≃+* ℂ, σ (x^2) = x^2) : CommutingOrbit x := by
  have e (σ : ℂ ≃+* ℂ) := sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow σ x 2).symm.trans (h σ))
  intro σ τ
  rcases e σ with a|a <;> rcases e τ with b|b <;> simp [a,b]

private def equalizer (σ τ : ℂ ≃ₐ[ℚ] ℂ) : IntermediateField ℚ ℂ where
  carrier := {x | σ (τ x) = τ (σ x)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq,map_add] at *
    rw [ha,hb]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq,map_mul] at *
    rw [ha,hb]
  one_mem' := by simp
  zero_mem' := by simp
  algebraMap_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq,map_inv₀] at *
    rw [ha]

theorem cyclotomic (h : CommutingOrbit x) (hx : IsIntegral ℤ x) : IsCyclotomicInteger x := by
  let K := ℚ⟮x⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional ((hx.tower_top (A := ℚ)))
  let L := normalClosure ℚ K ℂ
  have nc : IsNormalClosure ℚ K L :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  let : Normal ℚ L := nc.normal
  have eq (σ τ : ℂ ≃ₐ[ℚ] ℂ) : L ≤ equalizer σ τ := by
    unfold L
    rw [normalClosure_def]
    apply iSup_le
    intro f
    obtain ⟨ρ,e⟩ := extend_complex_embedding K f
    have le : K ≤ equalizer (ρ.trans σ |>.trans ρ.symm) (ρ.trans τ |>.trans ρ.symm) := by
      apply adjoin_simple_le_iff.mpr
      exact h ((ρ.trans σ).trans ρ.symm).toRingEquiv ((ρ.trans τ).trans ρ.symm).toRingEquiv
    rintro _ ⟨a,rfl⟩
    have key := le a.property
    change ρ.symm (σ (ρ (ρ.symm (τ (ρ a))))) = ρ.symm (τ (ρ (ρ.symm (σ (ρ a))))) at key
    change σ (τ (f a)) = τ (σ (f a))
    rw [← e]
    apply ρ.symm.injective
    simpa only [AlgEquiv.apply_symm_apply] using key
  let : IsMulCommutative (L ≃ₐ[ℚ] L) := by
    refine ⟨⟨?_⟩⟩
    intro f g
    obtain ⟨σ,e⟩ := extend_complex_embedding L (L.val.comp f.toAlgHom)
    obtain ⟨τ,d⟩ := extend_complex_embedding L (L.val.comp g.toAlgHom)
    apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    change (f (g a) : ℂ) = (g (f a) : ℂ)
    have ef (b : L) : σ b = (f b : ℂ) := e b
    have eg (b : L) : τ b = (g b : ℂ) := d b
    rw [← ef,← eg,← eg,← ef]
    exact eq σ τ a.property
  obtain ⟨n,ζ,pos,prim,le⟩ := rationalKroneckerWeber L {}
  exact isCyclotomicInteger_iff_integral_and_field.mpr
    ⟨hx,n,ζ,pos,prim,(IntermediateField.le_normalClosure K).trans le⟩

end CommutingOrbit

end CatLib
