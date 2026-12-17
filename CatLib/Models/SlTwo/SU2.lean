/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:14:56 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahPentagon
public import CatLib.Models.SlTwo.Realization

/-! # The modular tensor categories SU(2)ₖ

For every natural number `k`, set `q = exp(π i/(k+2))`. The category is
built from complex vector spaces graded by twice the spin, with the
truncated Clebsch–Gordan tensor product. The quantum Racah formula supplies
the associator, and `crossing` and `twist` supply the braiding and twist.
The Hilbert version uses orthonormal bases and the same real 6j matrices.

For the conventions on the coefficients see Poilblanc, Feiguin, Troyer,
Ardonne and Bonderson, [Appendix A.3](https://arxiv.org/abs/1210.5605).
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.SlTwo

/-- Orthogonal recoupling with `F = racahF k`. Coherence is proved for
the quantum-factorial formula with no additional input at any level. -/
def SU2.data (k : ℕ) : RecouplingData k := racahDataOfPentagon k (racahF_pentagon k)

/-- The complex modular tensor category `SU(2)ₖ`. Its objects are finite
graded vector spaces on the alcove `0,…,k`. -/
abbrev SU2 (k : ℕ) := (SU2.data k).Category

namespace SU2
variable (k : ℕ)

/-- The modular structure on the fusion tensor product, with vacuum-normalized
Hopf links `S(a,b) = sin((a+1)(b+1)π/(k+2)) / sin(π/(k+2))`. -/
abbrev modular : ModularTensorCategory ℂ (SU2 k) := (data k).modularFusionCategory

/-- The homogeneous simple `Vₐ` of spin `a/2`. -/
abbrev line (a : Weight k) : SU2 k := (data k).line a

/-- The weights index all simple isomorphism classes, without repetition. -/
abbrev labels : Weight k ≃ SimpleClass (SU2 k) := (data k).labels

/-- The category has exactly `k+1` simple isomorphism classes. -/
theorem rank : Nat.card (SimpleClass (SU2 k)) = k+1 := by
  rw [← Nat.card_congr (labels k), Nat.card_eq_fintype_card, Weight_card]

/-- The Grothendieck ring with basis `[Vₐ]` realizes the level-`k` fusion table. -/
def realization : FusionTable.Realization ℂ (table_laws k) :=
  (data k).realization

open CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The direct sum `Vₐ ⊗ Vᵦ ≅ ⨁ c, V_c` runs over `|a-b| ≤ c ≤ min (a+b) (2k-a-b)`
with `a+b+c` even. Each summand occurs once. -/
def tensorLines (a b : Weight k) :
    line k a ⊗ line k b ≅ ⨁ fun i : {c // fusion k a b c = 1} => line k i.val :=
  (data k).tensorLines a b

/-- The actual intertwiner space `Hom(V_c,V_a ⊗ V_b)` is one-dimensional
on allowed triangles, and zero-dimensional elsewhere. -/
theorem multiplicity (a b c : Weight k) :
    Module.finrank ℂ (line k c ⟶ line k a ⊗ line k b) = fusion k a b c :=
  (data k).line_multiplicity a b c

/-- `FPdim(Vₐ) = sin((a+1)π/(k+2)) / sin(π/(k+2))`. -/
@[simp] theorem line_fpDim (a : Weight k) : fusionFPDim ℂ (line k a) = qdim k a :=
  (data k).line_fpDim a

/-- The global dimension is `(k+2) / (2 sin²(π/(k+2)))` at all levels. -/
theorem globalFPDim : fusionGlobalFPDim (C := SU2 k) ℂ =
    ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) :=
  (data k).globalFPDim

/-- The ribbon trace on a simple line is the positive quantum integer `[a+1]`. -/
theorem trace_line (a : Weight k) :
    ((RibbonCategory.ribbon (C := SU2 k)).trace (𝟙 (line k a))).asHom =
      (qdim k a : ℂ) • 𝟙 (𝟙_ (SU2 k)) :=
  (data k).trace_line a

/-- The twist of `Vₐ` is `exp(π i a(a+2)/(2(k+2)))`. -/
theorem twist_line (a : Weight k) :
    (RibbonCategory.ribbon (C := SU2 k)).θ.hom.app (line k a) = twist k a • 𝟙 (line k a) :=
  (data k).twist_line a

/-- The categorical S-matrix in weight order, with `S(0,0) = 1`. -/
theorem sMatrix_eq :
    ((RibbonCategory.ribbon (C := SU2 k)).sMatrix ℂ).submatrix (labels k) (labels k) =
      complexS k :=
  (data k).sMatrix_eq

/-- Multiplication by the unitary vacuum entry converts categorical Hopf
links to the Kac–Peterson sine matrix. -/
theorem normalizedS_eq (a b : Weight k) :
    (sineMatrix k 0 0 : ℂ) *
      (RibbonCategory.ribbon (C := SU2 k)).sMatrix ℂ (labels k a) (labels k b) =
        (sineMatrix k a b : ℂ) := by
  have h := congrFun (congrFun (sMatrix_eq k) a) b
  change _ * (((RibbonCategory.ribbon (C := SU2 k)).sMatrix ℂ).submatrix
    (labels k) (labels k)) a b = _
  rw [h]
  change _ * ((sineMatrix k a b / sineMatrix k 0 0 : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (sineMatrix_zero_zero_ne_zero k)]

/-- The unitary model of `SU(2)ₖ` on graded Hilbert spaces. -/
abbrev Hilbert := (data k).HilbertCategory

/-- Orthogonality of the real Racah matrices, unitary exchange phases
and positive ribbon traces give a unitary modular tensor category. -/
@[instance_reducible] instance unitaryModular : UMTC (Hilbert k) :=
  (data k).unitaryModular (racahF_real k)

-- The tensor product on `Recoupled` is fixed before a scalar field is inferred.
-- Project the inherited structures onto this same tensor product.
instance hilbertRigid : RigidCategory (Hilbert k) := (unitaryModular k).rigid

instance hilbertMonoidalPreadditive : MonoidalPreadditive (Hilbert k) :=
  (unitaryModular k).monoidalPreadditive

instance hilbertIsFusion : IsFusionCategory ℂ (Hilbert k) :=
  (unitaryModular k).toFusionCategory.toIsFusionCategory

/-- Forgetting orthonormal bases is a braided monoidal equivalence to `SU(2)ₖ`. -/
abbrev forgetBases : Hilbert k ≌ SU2 k := (data k).hilbertEquivalence

instance : (forgetBases k).functor.Additive := { map_add := rfl }
instance : (forgetBases k).functor.Linear ℂ := { map_smul := fun _ _ => rfl }

/-- The simple objects of the Hilbert model use the same weights. -/
def hilbertLabels : Weight k ≃ SimpleClass (Hilbert k) :=
  GradedHilbert.Recoupled.numbering (data k).recoupling (labels k)

/-- The equivalence intertwines the two ribbon twists. -/
theorem forget_twist (X : Hilbert k) :
    (forgetBases k).functor.map ((RibbonCategory.ribbon (C := Hilbert k)).θ.hom.app X) =
      (RibbonCategory.ribbon (C := SU2 k)).θ.hom.app ((forgetBases k).functor.obj X) := rfl

/-- The unitary model has the same categorical S-matrix in weight order. -/
theorem hilbert_sMatrix :
    ((RibbonCategory.ribbon (C := Hilbert k)).sMatrix ℂ).submatrix
      (hilbertLabels k) (hilbertLabels k) = complexS k := by
  let : (GradedHilbert.Recoupled.forget (data k).recoupling).Additive := { map_add := rfl }
  let : (GradedHilbert.Recoupled.forget (data k).recoupling).Linear ℂ := { map_smul := fun _ _ => rfl }
  exact (GradedHilbert.Recoupled.sMatrix_numbered (data k).recoupling
    (data k).ribbon (labels k)).trans (sMatrix_eq k)

end SU2
end CatLib.SlTwo
