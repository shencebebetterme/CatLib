import CatLib.TQFT.LinkingSurgery

/-! # Linking forms of a two-component link and both surgery stabilizations -/

noncomputable section
open CategoryTheory CatLib FusionCenter LinkingMatrix
open scoped Classical

section Pair

/-- Two zero-framed components of mutual linking number `m`. -/
private def pair (m : ℤ) : Matrix Bool Bool ℤ := ofFramings (fun _ => 0) (fun _ _ => m)

private theorem pair_symm (m : ℤ) : (pair m).IsSymm :=
  ofFramings_isSymm _ (fun _ _ => rfl)

example (m : ℤ) : slide (pair m) false true 1 false false = 2 * m := by
  rw [slide_framing _ (pair_symm m)]
  simp [pair]

example (m : ℤ) : slide (pair m) false true (-1) false true = m := by
  rw [slide_row _ _ _ (by decide)]
  simp [pair]

/-- Reversing one orientation negates the matrix, hence `σ = −σ = 0`.
This includes the positive Hopf link `m = 1` and the singular case `m = 0`. -/
private theorem pair_signature (m : ℤ) : signature (pair m) = 0 := by
  let ε : Bool → ℤˣ := fun b => if b then -1 else 1
  have h : reorient (pair m) ε = -(pair m) := by
    ext i j
    cases i <;> cases j <;> simp [pair, reorient, ε]
  have hσ := signature_reorient (pair m) ε
  rw [h, signature_neg] at hσ
  omega

example (t : ℤ) : signature (slide (pair 1) false true t) = 0 := by
  rw [signature_slide _ (by decide), pair_signature]

example (s t : ℤ) : signature (stabilize (slide (pair s) false true t) (-1)) = -1 := by
  rw [signature_stabilize_negative, signature_slide _ (by decide), pair_signature]
  rfl

end Pair

section Surgery

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
    (hm : r.IsModular k) (D : kˣ)
    (hD : (D : k) ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

local notation "b" => RibbonStructure.surgeryCorrection k r hm D

example {i j : ι} (hij : i ≠ j) (v : k) : normalized D b (slide A i j 1) v =
    normalized D b A v :=
  normalized_slide D b A hij 1 v

example (v : k) : normalized D b (stabilize A 1) (v * r.kirbyUnknot k 1) =
    normalized D b A v :=
  normalized_stabilize_positive D A r hm v

include hD in
example (v : k) : normalized D b (stabilize A (-1)) (v * r.kirbyUnknot k (-1)) =
    normalized D b A v :=
  normalized_stabilize_negative D A r hm hD v

example : normalized D b (stabilize (0 : Matrix Empty Empty ℤ) 1)
    (r.kirbyUnknot k 1) = (D : k)⁻¹ := by
  simpa using normalized_stabilize_positive D (0 : Matrix Empty Empty ℤ) r hm 1

include hD in
example : normalized D b (stabilize (0 : Matrix Empty Empty ℤ) (-1))
    (r.kirbyUnknot k (-1)) = (D : k)⁻¹ := by
  simpa using normalized_stabilize_negative D (0 : Matrix Empty Empty ℤ) r hm hD 1

end Surgery

#print axioms formSignature_prod
#print axioms signature_congr
#print axioms signature_neg
#print axioms signature_diagonal
#print axioms signature_reindex
#print axioms signature_reorient
#print axioms signature_fromBlocks
#print axioms slide_framing
#print axioms slide_slide
#print axioms signature_slide
#print axioms signature_stabilize
#print axioms pair_signature
#print axioms normalized_fromBlocks
#print axioms normalized_slide
#print axioms normalized_stabilize_positive
#print axioms normalized_stabilize_negative
#print axioms normalized_zero_framed
