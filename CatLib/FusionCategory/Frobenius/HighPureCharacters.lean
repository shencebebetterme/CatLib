/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:18:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColorPadding

/-! # The pure braid character test on high-content unit blocks

A decomposition of the repeated object may use many copies of a
simple. On a fixed word the fold to one copy of each simple is split
injective, even though the fold on the whole direct sum need not be.
After padding one can thus use a fixed set of colors, one per simple class.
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

attribute [local instance] Abelian.hasFiniteBiproducts

section Fold
variable {J : Type*} (F : I → C) [HasBiproduct F] (v : J → I) [HasBiproduct (F ∘ v)]

def foldColors : (⨁ (F ∘ v)) ⟶ ⨁ F :=
  biproduct.desc (fun j => biproduct.ι F (v j))

omit [BraidedCategory C] in
theorem foldColors_split (w : Fin n → J) :
    ∃ r : ambient F n ⟶ word (F ∘ v) w,
      (incl (F ∘ v) w ≫ BraidPadding.powerMap (foldColors F v) n) ≫ r = 𝟙 _ := by
  induction n with
  | zero => exact ⟨𝟙 _,by simp [incl,BraidPadding.powerMap]⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih (w ∘ Fin.succ)
    refine ⟨r ⊗ₘ biproduct.π F (v (w 0)),?_⟩
    rw [incl,BraidPadding.powerMap,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,hr,
      foldColors,biproduct.ι_desc,biproduct.ι_π_self]
    exact id_tensorHom_id _ _

theorem supported_of_word (S : C) (w : Fin n → J) (c : stabilizer w) {x : ℂ}
    (hx : (multiplicityAction w ℂ (F ∘ v) S c).HasEigenvalue x) :
    SupportedSpectrum F x 0 S := by
  obtain ⟨u,hu,hn⟩ := hx.exists_hasEigenvector
  have he : u ≫ coloredMove (F ∘ v) w c = x • u := Module.End.mem_eigenspace_iff.mp hu
  refine ⟨n,c.val,u ≫ incl (F ∘ v) w ≫ BraidPadding.powerMap (foldColors F v) n,
    ?_,?_,fun _ _ _ => Nat.zero_le _⟩
  · intro hz
    obtain ⟨r,hr⟩ := foldColors_split F v w
    apply hn
    simpa only [Category.assoc u,hr,Category.comp_id,zero_comp] using congrArg (· ≫ r) hz
  · rw [Category.assoc,Category.assoc,← BraidPadding.move_powerMap,← Category.assoc (incl _ _),
      ← coloredMove_incl,← Category.assoc,← Category.assoc,he,Linear.smul_comp,Linear.smul_comp,
      Category.assoc]

end Fold

variable [Fintype I] (F : I → C)

/-- For sufficiently large multiplicities in every color, pure braids have
integral trace on the tensor-unit block. -/
def HighPureCharacters : Prop :=
  ∃ M : ℕ, ∀ (n : ℕ) (w : Fin n → I), (∀ i, M ≤ content w i) →
    ∀ c : stabilizer w, endpointPerm n c.val = 1 →
      IsIntegral ℤ (LinearMap.trace ℂ _ (multiplicityAction w ℂ F (𝟙_ C) c))

theorem integral_of_high_pure (h : HighPureCharacters F) (hs : ∀ i, Simple (F i))
    (hd : ∀ i, ∃ j, Nonempty ((F i)ᘁ ≅ F j)) {x : ℂ}
    (hx : SupportedSpectrum F x 0 (𝟙_ C)) : IsIntegral ℤ x := by
  obtain ⟨M,ht⟩ := h
  obtain ⟨m,hm,n,w,c,hw,hc,he⟩ := (hx.raise hs hd M).detect
  refine IsIntegral.of_pow hm (isIntegral_eigenvalue_of_integral_traces _ ?_ he)
  intro l _
  rw [← map_pow]
  apply ht n w hw
  change endpointPerm n (c.val ^ l) = 1
  rw [map_pow,hc,one_pow]

theorem high_pure_of_spectrum (h : MonochromaticBraidSpectrum ℂ C) :
    HighPureCharacters F := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  exact ⟨0,fun _ w _ c _ => character_isIntegral w ℂ F (𝟙_ C) h c⟩

theorem high_pure_iff [Fintype (SimpleClass C)] :
    HighPureCharacters (SimpleClass.rep (C := C)) ↔ MonochromaticBraidSpectrum ℂ C := by
  refine ⟨?_,high_pure_of_spectrum _⟩
  intro h
  apply (highUnitBraidSpectrum_iff ℂ).mp
  intro X n
  refine ⟨n,le_rfl,?_⟩
  intro b x hx
  obtain ⟨m,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition ℂ X
  obtain ⟨k,hk,w,c,_,hc⟩ := detects_power (fun i => (v i).rep) (𝟙_ C) b
    (retract_spectrum ⟨e.hom,e.inv,e.hom_inv_id⟩ b hx)
  refine IsIntegral.of_pow hk (integral_of_high_pure _ h (fun _ => inferInstance) ?_
    (supported_of_word SimpleClass.rep v (𝟙_ C) w c hc))
  intro i
  let := simple_rightDual ℂ i.rep
  exact ⟨fusionDualClass ℂ i,⟨(SimpleClass.repOfIso (i.repᘁ : C)).symm⟩⟩

end CatLib.Frobenius.ColoredBraid
