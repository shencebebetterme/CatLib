module

public import CatLib.TQFT.Linking
public import CatLib.TQFT.FramingSurgery

/-!
# The surgery normalization for an integral linking matrix

Here `n` and `σ` are computed from the matrix. The remaining input `v` is
the dimension-weighted link evaluation. The slide theorem addresses the
normalization factor. The two stabilization theorems also evaluate the
added Kirby-colored component using the ribbon category.

See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§4.1, formula (4.1.2).
-/

@[expose] public section
noncomputable section

namespace CatLib.LinkingMatrix
open CategoryTheory Matrix FusionCenter ModularFunctor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : Type*} [Field k] (D a : kˣ) (A : Matrix ι ι ℤ)

/-- For linking matrix `A` of size `n`, normalize `v` by `D^(−n−1) a^σ(A)`. -/
def normalized (v : k) : k :=
  surgeryScalar D a (Fintype.card ι) (signature A) v

/-- The empty presentation has normalized value `D⁻¹`. -/
@[simp] theorem normalized_empty [IsEmpty ι] : normalized D a A 1 = (D : k)⁻¹ := by
  simp [normalized]

/-- The product of the two normalized factors carries a correction `D`
when taking a split union, with matrix `A ⊕ B`. -/
theorem normalized_fromBlocks (B : Matrix κ κ ℤ) (u v : k) :
    normalized D a (fromBlocks A 0 0 B) (u * v) =
      (D : k) * normalized D a A u * normalized D a B v := by
  rw [normalized, Fintype.card_sum, signature_fromBlocks, surgeryScalar_split]
  rfl

/-- The order in which the components are listed has no effect on the factor. -/
theorem normalized_reindex (e : ι ≃ κ) (v : k) :
    normalized D a (reindex e e A) v = normalized D a A v := by
  rw [normalized, signature_reindex, Fintype.card_congr e.symm]
  rfl

/-- Component orientation signs leave the surgery correction unchanged. -/
theorem normalized_reorient (ε : ι → ℤˣ) (v : k) :
    normalized D a (reorient A ε) v = normalized D a A v := by
  rw [normalized, signature_reorient]
  rfl

/-- A unimodular basis change `A ↦ Pᵀ A P` leaves the correction unchanged. -/
theorem normalized_congr (P : Matrix ι ι ℤ) (hP : IsUnit P) (v : k) :
    normalized D a (Pᵀ * A * P) v = normalized D a A v := by
  rw [normalized, signature_congr A P hP]
  rfl

/-- The surgery normalization factor is unchanged by a slide `i ↦ i + t j`. -/
theorem normalized_slide {i j : ι} (hij : i ≠ j) (t : ℤ) (v : k) :
    normalized D a (slide A i j t) v = normalized D a A v := by
  rw [normalized, signature_slide A hij]
  rfl

section Modular

variable [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular k)
    (hD : (D : k) ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)

local notation "b" => RibbonStructure.surgeryCorrection k r hm D

/-- The split Kirby component of framing `+1` raises `σ` by one, and the
factor `D⁻¹ (D / p+)` cancels its evaluation. -/
theorem normalized_stabilize_positive (v : k) :
    normalized D b (stabilize A 1) (v * r.kirbyUnknot k 1) = normalized D b A v := by
  rw [normalized, Fintype.card_sum, Fintype.card_unit, signature_stabilize_positive]
  exact r.surgeryScalar_stabilize_positive k hm D _ _ v

include hD in
/-- For `D² = K`, a split Kirby component of framing `−1` lowers `σ` by
one and contributes `p−`, canceled by `D⁻¹ (D / p+)⁻¹`. -/
theorem normalized_stabilize_negative (v : k) :
    normalized D b (stabilize A (-1)) (v * r.kirbyUnknot k (-1)) = normalized D b A v := by
  rw [normalized, Fintype.card_sum, Fintype.card_unit, signature_stabilize_negative]
  exact r.surgeryScalar_stabilize_negative k hm D hD _ _ v

include hD in
/-- The single zero-framed Kirby component contributes `D⁻² K = 1`. -/
theorem normalized_zero_framed :
    normalized D a (0 : Matrix Unit Unit ℤ) (r.kirbyUnknot k 0) = 1 := by
  have sig : signature (0 : Matrix Unit Unit ℤ) = 0 := by
    simpa using (signature_diagonal (fun _ : Unit => (0 : ℤ)))
  rw [normalized, Fintype.card_unit, sig]
  exact r.surgeryScalar_zero_framed k D hD a

end Modular
end CatLib.LinkingMatrix
