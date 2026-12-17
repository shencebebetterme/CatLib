/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:47:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalNorm
public import CatLib.FusionCategory.Frobenius.CyclicShift
public import CatLib.FusionCategory.Frobenius.Converse
public import CatLib.NumberTheory.FinitePlaceExtension

/-! # From a contractive closing map to intrinsic divisibility

The word norm may depend on the finite place. The scalar bound can be
read in a word endomorphism space, without descending a whole category
or a chosen system of bases to a number field. The only algebraicity
needed by this route is that of the pivotal dimensions.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField
open scoped NNReal CategoryTheory.Prod

attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    (p : PivotalStructure C) (V : C) (D : ℂ) (w : AbsoluteValue ℂ ℝ≥0)

/-- At this place a word norm on a Deligne product makes the diagonal
contractive. In particular this specifies neither a norm on the simple
summands nor a common basis for all places. -/
def HasContractiveDiagonal : Prop :=
  ∃ (E : Type 1) (_ : Category.{0} E) (_ : FusionCategory ℂ E)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (r : PivotalStructure E) (Word : E → Prop) (s : WordNormBounds r Word),
    (∀ {A B}, Word A → Word B → ∀ (c : ℂ) (f : A ⟶ B), s.size (c • f) = w c * s.size f) ∧
      Word (T.tensor.obj.obj (V, mop V)) ∧ s.size (deligneDiagonal ℂ T p V D).asHom ≤ 1

section Close

variable {E : Type 1} [Category.{0} E] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    {r : PivotalStructure E} {Word : E → Prop} (s : WordNormBounds r Word)
local notation "J" => T.tensor.obj

/-- A sufficient set of inputs from §§5–8. The test columns implement
the two closing strands. Their action on the representing object is
tested before tracing. The uniform bound is on the maps in the finite
expansion of the iterates, with no bound on the number of summands. -/
theorem hasContractiveDiagonal_of_expansion
    (hL : ∀ (X : C) [Simple X],
      pivotalDimension ℂ r ((J).obj (X, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension ℂ p X)
    (hR : ∀ (Y : C) [Simple Y],
      pivotalDimension ℂ r ((J).obj (𝟙_ C, mop Y)) = pivotalDimension ℂ p Y)
    (hs : s.DirectSumBounds)
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a)
    (scalar : ∀ {A B}, Word A → Word B → ∀ (c : ℂ) (f : A ⟶ B), s.size (c • f) = w c * s.size f)
    (hV : Word ((J).obj (V, mop V))) {X W B : E} (hX : Word X) (hW : Word W)
    (hl : s.HasScalarLifts B) (dim : pivotalDimension ℂ r B = D)
    (L : X ⊗ B ⟶ B) (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B)
    {ι : Type*} [Fintype ι] (Z : ι → E) (hZ : ∀ j, Word (Z j)) (F : ∀ j, Z j ⟶ W)
    (M : ℝ≥0) (hd : ∀ m : ℕ, 0 < m → ∃ (n : ℕ) (j : Fin n → ι)
      (g : ∀ a, actionWord X W m ⟶ Z (j a)),
      (∀ a, s.size (g a) ≤ M) ∧ iteratedAction L π m ≫ i = ∑ a, g a ≫ F (j a))
    (close : (X ⟶ 𝟙_ E) → End ((J).obj (V, mop V)))
    (bound : ∀ R, s.size (close R).asHom ≤ s.size R)
    (test : (V ⟶ V) → (V ⟶ V) → (𝟙_ E ⟶ X))
    (pair : ∀ R a b, test a b ≫ R =
      comparisonTrace ℂ r.iso _ ((J).map (a ×ₘ b.mop) ≫ (close R).asHom) • 𝟙 (𝟙_ E))
    (act : ∀ a b, (λ_ B).inv ≫ test a b ▷ B ≫ L = comparisonTrace ℂ p.iso V (a ≫ b) • 𝟙 B) :
    HasContractiveDiagonal p V D w := by
  refine ⟨E, inferInstance, inferInstance, T, r, Word, s, scalar, hV, ?_⟩
  have eq : close (actionPartialTrace r L) = deligneDiagonal ℂ T p V D := by
    apply (deligneTrace_iff ℂ T p r hL hR D _).mp
    intro a b
    let : Simple (𝟙_ E) := FusionCategory.simpleUnit ℂ
    apply smul_left_injective ℂ (id_nonzero (𝟙_ E))
    dsimp only
    rw [← pair, actionPartialTrace_scalar ℂ r L _ _ (act a b), dim, mul_comm]
  rw [← eq]
  have shifts := s.hasControlledShifts hs w
    (fun m hm _ _ ↦ exists_pow_between_of_finitePlace v w hw m hm) scalar hX hW L π i hi
  exact (bound _).trans (s.trace_le_one_of_expansion hX hW hl shifts Z hZ F M hd)

end Close

variable [Fintype (SimpleClass C)]

/-- The local input is required only on nonzero objects obtained from
the center. The unit-ball implication allows rescaling the valuation. -/
def LocalTraceEstimates : Prop :=
  ∀ (Z : Center C), 𝟙 Z.1 ≠ 0 →
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (v : FinitePlace K),
      ∃ w : AbsoluteValue ℂ ℝ≥0, (∀ a : K, w (a : ℂ) ≤ 1 → v a ≤ 1) ∧
        HasContractiveDiagonal p Z.1 (sumSquares p) w

/-- Choosing extensions is automatic if the estimate is proved uniformly
for absolute values with the finite place's normalization. -/
theorem localTraceEstimates_of_extensions
    (h : ∀ (Z : Center C), 𝟙 Z.1 ≠ 0 →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (v : FinitePlace K)
        (u : AbsoluteValue ℂ ℝ≥0), (∀ a : K, (u (a : ℂ) : ℝ) = v a) →
          HasContractiveDiagonal p Z.1 (sumSquares p) u) :
    LocalTraceEstimates p := by
  intro Z hz K _ v
  obtain ⟨u, hu⟩ := exists_absoluteValue_of_finitePlace K v
  refine ⟨u, fun a ha ↦ ?_, h Z hz K v u hu⟩
  rw [← hu]
  exact_mod_cast ha

/-- The finite-place criterion can be applied directly to the algebraic
dimension ratio by using a single projected endomorphism at each place. -/
theorem sphericalDivisibility_of_local_traces (h : LocalTraceEstimates p) :
    SphericalDivisibility p := by
  intro X _
  have hD : IsIntegral ℤ (sumSquares p) :=
    IsIntegral.sum _ fun i _ ↦ (pivotalDimension_isIntegral ℂ p i.rep).pow 2
  have hx := pivotalDimension_isIntegral ℂ p X
  have ha : sumSquares p / pivotalDimension ℂ p X ∈ algebraicClosure ℚ ℂ :=
    div_mem (mem_algebraicClosure_iff'.mpr (hD.tower_top (A := ℚ)))
      (mem_algebraicClosure_iff'.mpr (hx.tower_top (A := ℚ)))
  apply isIntegral_of_local_tests (mem_algebraicClosure_iff.mp ha)
  intro K _ v
  let Z := centralInductionObj ℂ X
  let i : X ⟶ Z.1 := endCounitSection ℂ X
  let q : Z.1 ⟶ X := endCounit ℂ X
  have hiq : i ≫ q = 𝟙 X := endCounitSection_counit ℂ X
  have nz : 𝟙 Z.1 ≠ 0 := by
    intro hz
    apply id_nonzero X
    rw [← hiq, ← Category.id_comp q, hz, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨u, hu, E, c, f, T, r, Word, s, scalar, hword, hn⟩ := h Z nz K v
  exact ⟨u, hu, ratio_le_one_of_diagonal ℂ T p s u scalar i q hiq _ hword hn⟩

/-- These one-step local estimates also imply the original power bounds
on a fixed family of complex endomorphisms, via the monic annihilator. -/
theorem centralBounds_of_local_traces (h : LocalTraceEstimates p) : CentralBounds p :=
  (centralBounds_iff p).mpr (sphericalDivisibility_of_local_traces p h)

/-- The local estimates of §8 for all spherical categories suffice for
the intrinsic assertion in arbitrary universes. -/
theorem divisibility_of_local_traces
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
      (r : PivotalStructure E), r.IsSpherical → LocalTraceEstimates r)
    (A : Type*) [Category* A] [FusionCategory ℂ A] : Divisibility A :=
  divisibility_of_spherical (fun E _ _ _ r hr ↦
    sphericalDivisibility_of_local_traces r (h E r hr)) A

end CatLib.Frobenius
