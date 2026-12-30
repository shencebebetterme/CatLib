/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:17:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleSpectrum
public import CatLib.FusionCategory.Frobenius.MultidegreeProduct
public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Raising all color multiplicities of a braid eigenvector

Append stationary strands, tracking which summands can support the
eigenvector. A color and its dual restore the source to the tensor unit.
The extra multiplicity at the dual color can be discarded in the estimate.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] {n : ℕ}

variable (F : I → C) [HasBiproduct F]

/-- The specified eigenvalue occurs on a vector supported on words of
content at least `a` in every coordinate. -/
def SupportedSpectrum (x : ℂ) (a : I → ℕ) (S : C) : Prop :=
  ∃ (n : ℕ) (b : GroupOn n) (u : S ⟶ ambient F n), u ≠ 0 ∧
    u ≫ move F b = x • u ∧ ∀ w : Fin n → I, u ≫ proj F w ≠ 0 → a ≤ content w

variable {F} {x : ℂ} {a a' : I → ℕ} {S S' : C}

theorem SupportedSpectrum.extend [Simple S] (h : SupportedSpectrum F x a S) (i : I)
    (v : S' ⟶ S ⊗ F i) (hv : v ≠ 0)
    (ha : ∀ t, a' t ≤ (if i = t then 1 else 0) + a t) :
    SupportedSpectrum F x a' S' := by
  obtain ⟨m,b,u,hu,he,hs⟩ := h
  refine ⟨m+1,BraidPadding.addStrand m b,v ≫ (u ⊗ₘ biproduct.ι F i),?_,?_,?_⟩
  · let := mono_of_nonzero_from_simple hu
    let : Projective S := FusionCategory.projective ℂ S
    let : Injective S := injective_of_projective S
    intro hz
    apply hv
    have e := congrArg (· ≫ (Injective.factorThru (𝟙 S) u ⊗ₘ biproduct.π F i)) hz
    simpa only [Category.assoc,tensorHom_comp_tensorHom,Injective.comp_factorThru,
      biproduct.ι_π_self,id_tensorHom_id,Category.comp_id,zero_comp] using e
  · change _ ≫ BraidPadding.move (⨁ F) (BraidPadding.addStrand m b) = _
    rw [BraidPadding.move_addStrand,Category.assoc,tensorHom_comp_whiskerRight,he,
      MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,Linear.comp_smul,
      MonoidalCategory.tensorHom_def]
  · intro w hw t
    rw [proj,Category.assoc,tensorHom_comp_tensorHom] at hw
    have hi : i = w 0 := by
      by_contra hn
      rw [biproduct.ι_π_ne F hn] at hw
      simp at hw
    have hr : u ≫ proj F (w ∘ Fin.succ) ≠ 0 := by
      intro hz
      rw [hz] at hw
      simp at hw
    rw [content_succ,← hi]
    exact (ha t).trans (Nat.add_le_add_left (hs _ hr t) _)

theorem SupportedSpectrum.pair (h : SupportedSpectrum F x a (𝟙_ C))
    (i : I) [Simple (F i)] (j : I) (d : (F i)ᘁ ≅ F j)
    (ha : ∀ t, a' t ≤ (if i = t then 1 else 0) + a t) :
    SupportedSpectrum F x a' (𝟙_ C) := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  have h₁ := h.extend i (λ_ (F i)).inv (fun z => id_nonzero (F i)
    (by rw [← (λ_ (F i)).inv_hom_id,z,zero_comp])) ha
  let v := bendEquiv ℂ (F i) (F i) (𝟙 _)
  have hv : v ≠ 0 := (map_ne_zero_iff _ (bendEquiv ℂ (F i) (F i)).injective).mpr (id_nonzero _)
  apply h₁.extend j (v ≫ (whiskerLeftIso (F i) d).hom)
  · intro hz
    exact hv ((cancel_mono (whiskerLeftIso (F i) d).hom).mp (by rw [hz,zero_comp]))
  · intro t
    exact Nat.le_add_left _ _

theorem SupportedSpectrum.raise [Fintype I] (h : SupportedSpectrum F x 0 (𝟙_ C))
    (hs : ∀ i, Simple (F i)) (hd : ∀ i, ∃ j, Nonempty ((F i)ᘁ ≅ F j)) (M : ℕ) :
    SupportedSpectrum F x (fun _ => M) (𝟙_ C) := by
  induction M with
  | zero => exact h
  | succ M ih =>
    suffices ∀ s : Finset I, SupportedSpectrum F x
        (fun t => (if t ∈ s then 1 else 0) + M) (𝟙_ C) by
      simpa [Nat.add_comm] using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ih
    | @insert i s hi ihs =>
      obtain ⟨j,⟨d⟩⟩ := hd i
      let := hs i
      apply ihs.pair i j d
      intro t
      by_cases e : i = t
      · subst t
        simp [hi]
      · simp [e,Ne.symm e]

/-- A positive power has a pure braid representative in a large block. -/
theorem SupportedSpectrum.detect [Fintype I] (h : SupportedSpectrum F x a S) :
    ∃ (m : ℕ) (_ : 0 < m) (n : ℕ) (w : Fin n → I) (c : stabilizer w),
      a ≤ content w ∧ endpointPerm n c.val = 1 ∧
      (multiplicityAction w ℂ F S c).HasEigenvalue (x^m) := by
  obtain ⟨n,b,u,hu,he,hs⟩ := h
  obtain ⟨w,hw⟩ := exists_projection F hu
  obtain ⟨m,hm,hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (endpointPerm n b))
  have hp' : endpointPerm n (b^m) = 1 := by rw [map_pow,hp]
  have hv : (braidMultiplicityAction ℂ (⨁ F) S n b).HasEigenvector x u :=
    ⟨Module.End.mem_eigenspace_iff.mpr he,hu⟩
  have hv' := hv.pow_apply m
  rw [← map_pow] at hv'
  obtain ⟨c,hc,hx⟩ := eigenvalue_of_projection F (b^m) hp' hv' w hw
  exact ⟨m,hm,n,w,c,hs w hw,hc.symm ▸ hp',hx⟩

end CatLib.Frobenius.ColoredBraid
