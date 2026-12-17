/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Codegrees.CodegreeGalois
public import CatLib.Classification.RankThree.Codegrees.CodegreeCharacters
public import CatLib.FusionRing.RankThree.WeakIntegrality
public import CatLib.FusionCategory.Dimension.SphericalPerronField
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # Conjugating spherical dimensions to Frobenius–Perron dimensions

The FP projector realizes the ratio of the two global dimensions as an
object dimension. Every field containing the spherical dimensions thus
contains the FP global dimension. If the latter is irrational, an
automorphism moving it moves both dimension characters.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.RankTwo Matrix
open scoped Matrix
namespace CatLib.RankThree

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

alias globalFPDim_mem_sphericalDimensionField := CatLib.globalFPDim_mem_sphericalDimensionField_of_character

/-- In a spherical categorification of an irrational self-dual rank-three
table, one automorphism of ℂ simultaneously sends every simple dimension
to its positive Frobenius–Perron value. -/
theorem conjugate_spherical_to_FP (p : PivotalStructure C) (h : p.IsSpherical)
    (P : Parameters) (l : Fin 3 ≃ SimpleClass C) (hl : l 0 = fusionUnitClass ℂ)
    (htab : categoryTable ℂ l = selfDualTable P.k P.l P.m P.n)
    (hn : ¬ ∃ q : ℚ, fusionGlobalFPDim (C := C) ℂ = (q : ℝ)) :
    ∃ τ : ℂ ≃+* ℂ, ∀ i : Fin 3, τ (pivotalDimension ℂ p (l i).rep) = (P.dimension i : ℂ) := by
  classical
  let a (i : Fin 3) := pivotalDimension ℂ p (l i).rep
  let b (i : Fin 3) := (P.dimension i : ℂ)
  let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  have du : a 0 = 1 := by
    dsimp only [a]
    rw [hl]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have am (i j : Fin 3) : a i * a j = ∑ k, (selfDualTable P.k P.l P.m P.n i j k : ℂ) * a k := by
    rw [← htab]
    change pivotalDimension ℂ p _ * pivotalDimension ℂ p _ = _
    rw [← pivotalDimension_tensor, pivotalDimension_sum_simples, ← Equiv.sum_comp l]
    rfl
  have ha : P.CharacterEquations a := by
    refine ⟨du, ?_, ?_, ?_⟩
    · simpa [selfDualTable, Fin.sum_univ_three, du, pow_two] using am 1 1
    · simpa [selfDualTable, Fin.sum_univ_three, du, pow_two] using am 2 2
    · simpa [selfDualTable, Fin.sum_univ_three] using am 1 2
  obtain ⟨χ, hχ⟩ := ModularDimension.exists_character l P.dimension (htab ▸ P.dimension_character)
  have pos (i : SimpleClass C) : 0 < χ (GrothendieckRing.of i.rep) := by
    obtain ⟨j, rfl⟩ := l.surjective i
    rw [hχ]
    exact P.dimension_character.positive _
  have bu : b 0 = 1 := by
    have t := P.dimension_character.map_mul 0 0
    simp [selfDualTable, Fin.sum_univ_three] at t
    dsimp only [b]
    exact_mod_cast (mul_eq_left₀ (P.dimension_character.positive 0).ne').mp t
  have hb : P.CharacterEquations b := by
    obtain ⟨xx, yy, xy, _⟩ := P.dimension_equations
    exact ⟨bu, by dsimp only [b]; exact_mod_cast xx, by dsimp only [b]; exact_mod_cast yy,
      by dsimp only [b]; exact_mod_cast xy⟩
  have ad : a ⬝ᵥ a = ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
    simp only [dotProduct, ← pow_two]
    exact Equiv.sum_comp l (fun i => pivotalDimension ℂ p i.rep ^ 2)
  have bd : b ⬝ᵥ b = D := by
    dsimp only [D]
    rw [ModularDimension.globalFPDim_of_character χ pos, ← Equiv.sum_comp l]
    simp [dotProduct, b, ← pow_two, hχ]
  have na : a ⬝ᵥ a ≠ 0 := ad ▸ sphericalGlobalDimension_ne_zero p h
  have posb : 0 < ∑ i, (P.dimension i)^2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (P.dimension_character.positive i)) Finset.univ_nonempty
  have nb : b ⬝ᵥ b ≠ 0 := by
    change ∑ i, (↑(P.dimension i) : ℂ) * ↑(P.dimension i) ≠ 0
    exact_mod_cast (by simpa only [pow_two] using posb.ne')
  have field := globalFPDim_mem_sphericalDimensionField p h χ pos
  have alg : D ∈ algebraicClosure ℚ ℂ := field (algebraicClosure ℚ ℂ).toSubfield fun i =>
    mem_algebraicClosure_iff'.mpr ((FusionCenter.pivotalDimension_isIntegral ℂ p i.rep).tower_top (A := ℚ))
  obtain ⟨σ, ne⟩ := exists_complex_aut_moving alg (fun ⟨q, e⟩ => hn ⟨q, by dsimp only [D] at e; exact_mod_cast e.symm⟩)
  have moveA : σ ∘ a ≠ a := by
    intro e
    apply ne
    apply field (σ.toRingHom.eqLocusField (RingHom.id ℂ))
    intro i
    obtain ⟨j, rfl⟩ := l.surjective i
    exact congrFun e j
  have moveB : σ ∘ b ≠ b := by
    intro e
    apply ne
    rw [← bd, dotProduct, map_sum]
    simp only [map_mul, show ∀ i, σ (b i) = b i from congrFun e]
  obtain ⟨τ, eq⟩ := ha.conjugate_of_moved hb na nb σ moveA moveB
  exact ⟨τ, congrFun eq⟩

end CatLib.RankThree
