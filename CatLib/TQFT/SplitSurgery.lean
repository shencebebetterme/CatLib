module

public import CatLib.TQFT.KirbyEvaluation
public import CatLib.Modular.ProjectiveActionOver

/-!
# Split surgery and the one-component lens presentation

We use `L(p,1)` for surgery on an unknot of framing `p`. The split-union
formula is the connected-sum rule on surgery presentations. The linking
matrix is supplied alongside the diagram. These computations do not
assume a topological Kirby theorem or assert independence of presentation.

See Bakalov and Kirillov, *Lectures on Tensor Categories and Modular
Functors*, §4.1, especially (4.1.2) and Remark 4.1.14.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical

namespace CatLib
namespace LinkingMatrix

/-- A single component contributes `sign p`, including the null case `p = 0`. -/
theorem signature_single (p : ℤ) :
    signature (Matrix.diagonal (fun _ : Unit => p)) = Int.sign p := by
  rw [signature_diagonal, Fintype.sum_unique]
  rcases lt_trichotomy p 0 with h | h | h
  · simp [h, not_lt.mpr h.le, Int.sign_eq_neg_one_of_neg h]
  · subst p
    simp
  · simp [h, not_lt.mpr h.le, Int.sign_eq_one_of_pos h]

end LinkingMatrix

namespace TQFT.LinkDiagram
open FusionCenter

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C) (D a : kˣ)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "u" => fusionUnitClass (C := C) k

/-- Surgery on a family of diagrams with linking matrix `M` evaluates to
`D^(−|ι|−1) a^σ(M) RTΩ(A)`, with one Kirby color per component. -/
def surgery (M : Matrix ι ι ℤ) (A : (ι → L) → LinkDiagram L) : k :=
  LinkingMatrix.normalized D a M (kirby k r A)

/-- The connected-sum rule `Z(A ⊔ B) = D Z(A) Z(B)` for a split Kirby diagram. -/
theorem surgery_split (M : Matrix ι ι ℤ) (N : Matrix κ κ ℤ)
    (A : (ι → L) → LinkDiagram L) (B : (κ → L) → LinkDiagram L) :
    surgery k r D a (Matrix.fromBlocks M 0 0 N) (juxtapose A B) =
      (D : k) * surgery k r D a M A * surgery k r D a N B := by
  rw [surgery, kirby_juxtapose, LinkingMatrix.normalized_fromBlocks]
  rfl

/-- The empty presentation of `S³` has value `D⁻¹`. -/
theorem surgery_empty :
    surgery k r D a (0 : Matrix Empty Empty ℤ) (fun _ => empty) = (D : k)⁻¹ := by
  rw [surgery, kirby, WeightedColors.extend_empty, scalar_empty, LinkingMatrix.normalized_empty]

/-- The standard `L(p,1)` presentation, evaluated on the actual `p`-framed unknot. -/
def lens (p : ℤ) : k :=
  surgery k r D a (Matrix.diagonal fun _ : Unit => p) (fun c => unknot (c ()) p)

/-- For the one-component link the normalization uses `n = 1`, `σ = sign p`. -/
theorem lens_surgeryScalar (p : ℤ) :
    lens k r D a p = ModularFunctor.surgeryScalar D a 1 (Int.sign p) (r.kirbyUnknot k p) := by
  rw [lens, surgery, kirby_unknot, LinkingMatrix.normalized, Fintype.card_unit,
    LinkingMatrix.signature_single]

variable [IsAlgClosed k] (hm : r.IsModular k)
    (hD : (D : k) ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)
local notation "b" => RibbonStructure.surgeryCorrection k r hm D

/-- Lens surgery computes the higher Gauss sum `∑ᵢ θᵢ^p dᵢ²` with its signature correction. -/
theorem lens_eq_sum (p : ℤ) :
    lens k r D a p =
      (∑ i : L, twistScalar k r i ^ p * d i ^ 2) / (D : k) ^ 2 * (↑(a ^ Int.sign p) : k) := by
  rw [lens_surgeryScalar, r.kirbyUnknot_eq_sum k, ModularFunctor.surgeryScalar,
    show -((1 : ℕ) : ℤ) - 1 = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, div_eq_mul_inv, mul_comm ((D : k)^2)⁻¹]

include hD in
/-- The `0`-framed presentation of `S¹ × S²` has value `1`. -/
theorem lens_zero : lens k r D a 0 = 1 := by
  rw [lens_surgeryScalar, Int.sign_zero]
  exact r.surgeryScalar_zero_framed k D hD a

/-- The positive blow-up presentation of `S³` gives the empty value `D⁻¹`. -/
theorem lens_one : lens k r D b 1 = (D : k)⁻¹ := by
  rw [lens_surgeryScalar, show Int.sign 1 = 1 from rfl]
  simpa only [zero_add, one_mul, ModularFunctor.surgeryScalar_empty] using
    r.surgeryScalar_stabilize_positive k hm D 0 0 1

include hD in
/-- The negative blow-up has the same value `D⁻¹`. -/
theorem lens_neg_one : lens k r D b (-1) = (D : k)⁻¹ := by
  rw [lens_surgeryScalar, show Int.sign (-1) = -1 from rfl]
  simpa only [zero_add, one_mul, zero_sub, ModularFunctor.surgeryScalar_empty] using
    r.surgeryScalar_stabilize_negative k hm D hD 0 0 1

/-- The vacuum row and column of `S / D` turn the Gauss sum into a matrix coefficient. -/
theorem lens_vacuum_sum (p : ℤ) :
    lens k r D a p =
      (∑ i : L, r.sMatrix k i u / (D : k) * twistScalar k r i ^ p *
        (r.sMatrix k u i / (D : k))) * (↑(a ^ Int.sign p) : k) := by
  rw [lens_eq_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.sMatrix_comm k i u, sMatrix_vacuum_over]
  ring

/-- In the inverse-twist convention for the modular group, `T^(−p) = diag(θᵢ^p)`. -/
theorem translation_neg_pow (p : ℤ) :
    (ribbonTranslationGLOver k r ^ (-p)).val =
      Matrix.diagonal (fun i : L => twistScalar k r i ^ p) := by
  cases p with
  | ofNat n =>
    change (ribbonTranslationGLOver k r ^ (-(n : ℤ))).val =
      Matrix.diagonal (fun i : L => twistScalar k r i ^ (n : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    simp only [zpow_natCast]
    exact Matrix.diagonal_pow (twistScalar k r) n
  | negSucc n =>
    change (ribbonTranslationGLOver k r ^ (-(-((n + 1 : ℕ) : ℤ)))).val =
      Matrix.diagonal (fun i : L => twistScalar k r i ^ (-((n + 1 : ℕ) : ℤ)))
    rw [neg_neg, zpow_natCast, Units.val_pow_eq_pow_val]
    simp only [zpow_neg, zpow_natCast, ← inv_pow]
    exact Matrix.diagonal_pow (fun i => (twistScalar k r i)⁻¹) (n + 1)

/-- With `s = S / D`, the lens presentation evaluates to
`(s T^(−p) s)₀₀ a^sign(p)` for every integer framing. -/
theorem lens_vacuum (p : ℤ) :
    let s := Matrix.of (fun i j : L => r.sMatrix k i j / (D : k))
    lens k r D a p =
      (s * (ribbonTranslationGLOver k r ^ (-p)).val * s) u u * (↑(a ^ Int.sign p) : k) := by
  dsimp only
  rw [lens_vacuum_sum, translation_neg_pow, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply, r.sMatrix_comm k i u]

end TQFT.LinkDiagram
end CatLib
