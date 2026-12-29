/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:16:30 +08:00
-/
module

public import CatLib.Classification.RankFive.SectorOrbit
public import CatLib.Classification.RankFive.QuarticRow

/-! # Excluding ordinary codegrees below four in quartic degree

In the notation of S. Palcoux, hexagon 2611.00986v3, Lemma 6.1 and
§6.3, the four Perron columns carry one positive integral entry m. The
diagonal entry is f − 4m. The twist inequality excludes f ≤ 3 at once.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory CharacterProjector IntrinsicSphericalization
open BalancedCover SphericalCharacter Codegree Sector
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "D" => Cover C
local notation "A" => centralClass (coverPivotal C) (coverPivotal_spherical C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "O" => rowOrbit (d)

theorem four_le_ordinary_four (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 4)
    (χ : R) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ)
    (f : ℕ) (h : dualCodegree χ = f) : 4 ≤ f := by
  let := Fintype.ofEquiv _ (rowEquiv rank)
  let := SimpleClass.fintype ℂ (D)
  obtain ⟨σ,move⟩ := moving irr
  have outside : χ ∉ (O) := by
    intro hχ
    obtain ⟨τ,e⟩ := (mem_rowOrbit _ _).mp hχ
    exact orbit_ne_fixed rational (perron_ne move) τ e
  have card : (O).card = 4 := (card_perron_rows rank irr).trans deg
  have all : Finset.univ = insert χ (O) := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,row_card rank,Finset.card_insert_of_notMem outside,card]
  let ρ := ordinaryRows C χ
  have fixed (τ : G) : τ.toRingHom.comp ρ = ρ :=
    congrArg (fun a : R => a.comp (forgetGrothendieckRing C)) (rational τ)
  have hf : dualCodegree ρ = 2 * f := by
    change dualCodegree (χ.comp (forgetGrothendieckRing C)) = _
    rw [ordinaryCodegree_pullback,h]
  obtain ⟨m,a,pos,diag,entry,bound,_⟩ := perron_orbit_bound C ρ fixed hf
  have sum := ordinary_induction_sum C ((row_card rank).trans rank.symm) ρ
  rw [all,Finset.sum_insert outside,diag,Finset.sum_congr rfl entry,Finset.sum_const,
    card,hf] at sum
  have rel : a + 4 * m = (f:ℤ) := by
    have : (a : ℂ) + 4 * m = f := by simpa [nsmul_eq_mul,mul_div_cancel_left₀] using sum
    exact_mod_cast this
  rw [card] at bound
  norm_num at bound
  by_contra! small
  interval_cases f <;> norm_num at rel bound <;> nlinarith

end CatLib.RankFive
