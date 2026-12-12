module

public import CatLib.FusionCategory.SubcategoryProjector
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.Modular.NondegenerateSMatrix

/-!
# Encircling a strand by a formal color

A weighted sum of open Hopf links defines a natural endomorphism of the
identity. The Kirby weights `dⱼ` give `K` times the actual isotypic
projector onto copies of the tensor unit. See Bakalov–Kirillov,
*Lectures on Tensor Categories and Modular Functors*, §§3.1 and 4.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "K" => ∑ i : L, d i ^ 2
local notation "u" => fusionUnitClass (C := C) k

/-- Tensoring the Kirby color `Ω` with any object `X` gives `dim(X) • Ω`.
Here `fusionMatrix k X` has input labels in its columns. -/
theorem kirbyColor_fusion (X : C) :
    (Nat.castRingHom k).mapMatrix (fusionMatrix k X) *ᵥ d = ribbonTrace k r X (𝟙 X) • d := by
  have simple (i : L) :
      (Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep) *ᵥ d = d i • d := by
    funext l
    exact dual_fusion_dimension_sum_over k r i l
  have dim : ribbonTrace k r X (𝟙 X) = ∑ i : L, (Module.finrank k (i.rep ⟶ X) : k) * d i :=
    ribbonTrace_sum_simples k r (𝟙 (𝟭 C)) X
  rw [fusionMatrix_eq_sum, map_sum, sum_mulVec, dim, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, Matrix.smul_mulVec, simple, mul_smul, Nat.cast_smul_eq_nsmul]

/-- Close the last strand of the monodromy `c(j,X) ∘ c(X,j)` and
extend linearly to the formal color `∑ⱼ wⱼ [Xⱼ]`. -/
def weightedLoop (w : L → k) : 𝟭 C ⟶ 𝟭 C where
  app X := ∑ j, w j • pivotalPartialRight r.toPivotal (doubleBraiding X j.rep).hom
  naturality {X Y} f := by
    change f ≫ _ = _ ≫ f
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
    refine Finset.sum_congr rfl fun j _ => congrArg (w j • ·) ?_
    exact pivotalPartialRight_naturality _ _ f _ _ (by simp [doubleBraiding])

/-- On a simple strand the weighted loop acts by `(∑ⱼ S(i,j) wⱼ) / dᵢ`. -/
theorem weightedLoop_rep (w : L → k) (i : L) :
    (r.weightedLoop k w).app i.rep = ((∑ j, r.sMatrix k i j * w j) / d i) • 𝟙 i.rep := by
  simp only [weightedLoop, partialMonodromy_simple, ← ribbonTrace_id_eq_pivotalDimension,
    smul_smul, Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_div_assoc, mul_comm (w j)]

/-- The dual row `S(aᘁ,−)` isolates the `a`-isotypic part of every object,
with coefficient `K / dₐ`. This includes every multiplicity channel. -/
theorem weightedLoop_dual_row (hm : r.IsModular k) (a : L) :
    r.weightedLoop k (r.sMatrix k (fusionDualClass k a)) =
      (K / d a) • simpleSupportProjector k (fun i : L => i = a) := by
  apply (natTransSimpleEquiv k (𝟭 C) (𝟭 C)).injective
  funext i
  change (r.weightedLoop k _).app i.rep =
    (K / d a) • (simpleSupportProjector k (fun j : L => j = a)).app i.rep
  rw [weightedLoop_rep, sMatrix_orthogonality_over k r hm, simpleSupportProjector_rep]
  by_cases h : i = a
  · subst i
    simp
  · simp [h]

/-- A Kirby-colored meridian is exactly the natural transformation
`K • π₀`, where `π₀` projects each object onto its tensor-unit summands. -/
theorem weightedLoop_kirby (hm : r.IsModular k) :
    r.weightedLoop k d = K • simpleSupportProjector k (fun i : L => i = u) := by
  have vacuum : r.sMatrix k (fusionDualClass k u) = d := by
    funext i
    rw [sMatrix_move_dual_over k r hm, sMatrix_vacuum_over, ribbonSimpleDimension_dual_over]
  simpa only [vacuum, ribbonDimension_vacuum_over, div_one] using r.weightedLoop_dual_row k hm u

/-- A normalized Kirby loop fixes a summand of type `𝟙` and annihilates
every other simple summand, with arbitrary multiplicity in `X`. -/
theorem comp_normalized_kirbyLoop (hm : r.IsModular k) {X : C} (i : L) (f : i.rep ⟶ X) :
    f ≫ (K⁻¹ • (r.weightedLoop k d).app X) = if i = u then f else 0 := by
  rw [weightedLoop_kirby k r hm]
  change f ≫ (K⁻¹ • (K • (simpleSupportProjector k (fun j : L => j = u)).app X)) = _
  rw [inv_smul_smul₀ (ribbonGlobalDimension_ne_zero_over k r hm), comp_simpleSupportProjector]

/-- The normalized loop `K⁻¹ Ω` is idempotent on any strand. -/
theorem normalized_kirbyLoop_idempotent (hm : r.IsModular k) :
    (K⁻¹ • r.weightedLoop k d) ≫ (K⁻¹ • r.weightedLoop k d) = K⁻¹ • r.weightedLoop k d := by
  rw [weightedLoop_kirby k r hm, inv_smul_smul₀ (ribbonGlobalDimension_ne_zero_over k r hm),
    simpleSupportProjector_idempotent]

end CatLib.RibbonStructure
