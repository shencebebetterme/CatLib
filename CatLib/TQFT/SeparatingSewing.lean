module

public import CatLib.TQFT.Vacuum

/-!
# Sewing a separating circle on marked surfaces

Cutting a connected surface of genus `g + h` produces two surfaces carrying
the same seam label with opposite orientations. The dual label sits last on
the first piece, and the positive label sits first among the boundary labels
on the second. The actual gluing is the evaluation contraction of the seam.

The positive crossing conventions below make the movement of both handle
blocks explicit. Compare Bakalov–Kirillov, *Lectures on Tensor Categories
and Modular Functors*, Example 5.4.2 and Corollary 5.5.4.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical DirectSum TensorProduct
namespace CatLib.ModularFunctor
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C]

section Words
variable [MonoidalCategory C] [BraidedCategory C]

/-- Move the first boundary label `X` to the left of the prefix `P`
using the positive crossing `β_(⟦P⟧,X)`. -/
def seamFrontIso (P : List C) (X : C) (R : List C) :
    word (P ++ X :: R) ≅ X ⊗ word (P ++ R) :=
  (wordAppendIso P (X :: R)).symm ≪≫ (α_ (word P) X (word R)).symm ≪≫
    whiskerRightIso (β_ (word P) X) (word R) ≪≫ (α_ X (word P) (word R)) ≪≫
    whiskerLeftIso X (wordAppendIso P R)

/-- Shuffle the two prefixes together by crossing `⟦L⟧` over `⟦Q⟧`.
The inverse uses the negative crossing, even in a nonsymmetric category. -/
def mergePrefixesIso (P Q L R : List C) :
    word (P ++ L) ⊗ word (Q ++ R) ≅ word ((P ++ Q) ++ (L ++ R)) :=
  ((wordAppendIso P L).symm ⊗ᵢ (wordAppendIso Q R).symm) ≪≫
    { hom := tensorμ (word P) (word L) (word Q) (word R)
      inv := tensorδ (word P) (word L) (word Q) (word R)
      hom_inv_id := tensorμ_tensorδ _ _ _ _
      inv_hom_id := tensorδ_tensorμ _ _ _ _ } ≪≫
    (wordAppendIso P Q ⊗ᵢ wordAppendIso L R) ≪≫ wordAppendIso _ _

/-- Put the handles of the two pieces in the prescribed order,
`H^g, L, H^h, R ↦ H^(g+h), L, R`. -/
def mergeHandlesIso (H : C) (g h : ℕ) (L R : List C) :
    word (List.replicate g H ++ L) ⊗ word (List.replicate h H ++ R) ≅
      word (List.replicate (g + h) H ++ (L ++ R)) :=
  mergePrefixesIso (List.replicate g H) (List.replicate h H) L R ≪≫
    eqToIso (congrArg (fun P => word (P ++ (L ++ R))) (List.replicate_add g h H).symm)

end Words

variable (k : Type*) [Field k]

section Linear
variable [Preadditive C] [Linear k C] [MonoidalCategory C] (H : C)

/-- Expose the last boundary label `X` after all handles and labels. -/
def lastSeam (g : ℕ) (L : List C) (X : C) :
    surfaceBlock H g (L ++ [X]) ≃ₗ[k] (𝟙_ C ⟶ word (List.replicate g H ++ L) ⊗ X) :=
  Linear.homCongr k (Iso.refl (𝟙_ C))
    (eqToIso (congrArg word (List.append_assoc (List.replicate g H) L [X]).symm) ≪≫
      wordLastIso _ _)

/-- Pull the first boundary label `X` left through the handle prefix. -/
def firstSeam [BraidedCategory C] (h : ℕ) (R : List C) (X : C) :
    surfaceBlock H h (X :: R) ≃ₗ[k] (𝟙_ C ⟶ X ⊗ word (List.replicate h H ++ R)) :=
  Linear.homCongr k (Iso.refl (𝟙_ C)) (seamFrontIso _ _ _)

end Linear

section Sewing
variable [FusionCategory k C] [BraidedCategory C] (split : IsSplit k C)
    (H : C) (g h : ℕ) (L R : List C)

local notation "A" => word (List.replicate g H ++ L)
local notation "B" => word (List.replicate h H ++ R)

/-- The source of a separating sewing, with paired labels `Xᵢᘁ` and `Xᵢ`. -/
abbrev separatingSource :=
  ⨁ i : SimpleClass C, surfaceBlock H g (L ++ [(i.repᘁ : C)]) ⊗[k] surfaceBlock H h (i.rep :: R)

/-- Gluing a separating cut for any chosen handle object `H` in a split
braided fusion category. The inverse cuts the seam via the decomposition
of `ᘁB`, as in `Semisimple.sewingEquiv_symm_apply`. -/
def sewSeparating :
    separatingSource k H g h L R ≃ₗ[k] surfaceBlock H (g+h) (L ++ R) :=
  DirectSum.congrLinearEquiv (fun i : SimpleClass C =>
    TensorProduct.congr (lastSeam k H g L (i.repᘁ : C)) (firstSeam k H h R i.rep)) ≪≫ₗ
    Semisimple.sewingEquiv k split A B (IsMultifusionCategory.semisimple (k := k) _) ≪≫ₗ
    Linear.homCongr k (Iso.refl (𝟙_ C)) (mergeHandlesIso H g h L R)

/-- Insert a pair of vectors into the seam channel of `i`. -/
def seamPair (i : SimpleClass C) (f : surfaceBlock H g (L ++ [(i.repᘁ : C)]))
    (q : surfaceBlock H h (i.rep :: R)) : separatingSource k H g h L R :=
  DirectSum.lof k _ (fun j : SimpleClass C =>
    surfaceBlock H g (L ++ [(j.repᘁ : C)]) ⊗[k] surfaceBlock H h (j.rep :: R)) i (f ⊗ₜ[k] q)

/-- In a pure channel, bend the final dual strand of `f` across the seam
using evaluation, then restore the handle order. -/
theorem sewSeparating_seamPair (i : SimpleClass C)
    (f : surfaceBlock H g (L ++ [(i.repᘁ : C)])) (q : surfaceBlock H h (i.rep :: R)) :
    sewSeparating k split H g h L R (seamPair k H g h L R i f q) =
      firstSeam k H h R i.rep q ≫
        (Semisimple.bendLast k i.rep (i.repᘁ : C) A (lastSeam k H g L _ f)) ▷ B ≫
          (mergeHandlesIso H g h L R).hom := by
  simp only [sewSeparating, seamPair, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, TensorProduct.congr_tmul, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp]
  rw [← Category.assoc]
  exact congrArg (· ≫ (mergeHandlesIso H g h L R).hom)
    (Semisimple.sewingEquiv_cutBlock k split _ i (lastSeam k H g L _ f) (firstSeam k H h R _ q))

end Sewing

section Sphere
variable [FusionCategory k C] (split : IsSplit k C) (H : C)

/-- On the sphere both handle prefixes are empty, so gluing needs no braiding. -/
def sewSphere (L R : List C) :
    separatingSource k H 0 0 L R ≃ₗ[k] surfaceBlock H 0 (L ++ R) :=
  DirectSum.congrLinearEquiv (fun i : SimpleClass C =>
    TensorProduct.congr (lastSeam k H 0 L (i.repᘁ : C))
      (LinearEquiv.refl k (𝟙_ C ⟶ i.rep ⊗ word R))) ≪≫ₗ
    Semisimple.sewingEquiv k split (word L) (word R)
      (IsMultifusionCategory.semisimple (k := k) _) ≪≫ₗ
    Linear.homCongr k (Iso.refl (𝟙_ C)) (wordAppendIso L R)

/-- Sew two pairs of pants along `i` to present the four-point sphere block
as a direct sum of tensor products of the two fusion spaces. -/
def fourPointSewing (X Y Z T : C) :
    (⨁ i : SimpleClass C, (i.rep ⟶ X ⊗ Y) ⊗[k] (T ⟶ i.rep ⊗ Z)) ≃ₗ[k]
      surfaceBlock H 0 [X, Y, Z, (Tᘁ : C)] :=
  DirectSum.congrLinearEquiv (fun i : SimpleClass C =>
    TensorProduct.congr (sphereThree k H X Y i.rep).symm
      (sphereThree k H i.rep Z T).symm) ≪≫ₗ
    sewSphere k split H [X, Y] [Z, (Tᘁ : C)]

variable [IsAlgClosed k] [Fintype (SimpleClass C)]

/-- The four-point sphere has dimension `∑ᵢ N(X,Y;i) N(i,Z;T)`. -/
theorem fourPoint_finrank (X Y Z T : C) :
    Module.finrank k (surfaceBlock H 0 [X, Y, Z, (Tᘁ : C)]) =
      ∑ i : SimpleClass C, fusionMultiplicity k X Y i.rep * fusionMultiplicity k i.rep Z T :=
  sewing_finrank (fun i : SimpleClass C => i.rep ⟶ X ⊗ Y)
    (fun i : SimpleClass C => T ⟶ i.rep ⊗ Z)
    (fourPointSewing k (split_of_isAlgClosed C k) H X Y Z T)

end Sphere

section Canonical
variable [IsAlgClosed k] [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (g h : ℕ) (L R : List C)

/-- Separating sewing for categorical surface blocks. Each component uses
the canonical handle `H = ⨁ i, Xᵢ ⊗ Xᵢᘁ` and retains all multiplicity spaces. -/
def separatingSewing :
    (⨁ i : SimpleClass C, block k C g (L ++ [(i.repᘁ : C)]) ⊗[k] block k C h (i.rep :: R)) ≃ₗ[k]
      block k C (g+h) (L ++ R) :=
  sewSeparating k (split_of_isAlgClosed C k) (handle k C) g h L R

/-- The separating dimension recurrence is the rank of the constructed
sewing equivalence, `dim V(g+h) = ∑ᵢ dim V(g,iᘁ) dim V(h,i)`. -/
theorem separating_finrank :
    Module.finrank k (block k C (g+h) (L ++ R)) =
      ∑ i : SimpleClass C, Module.finrank k (block k C g (L ++ [(i.repᘁ : C)])) *
        Module.finrank k (block k C h (i.rep :: R)) :=
  sewing_finrank (fun i : SimpleClass C => block k C g (L ++ [(i.repᘁ : C)]))
    (fun i : SimpleClass C => block k C h (i.rep :: R)) (separatingSewing k g h L R)

end Canonical

end CatLib.ModularFunctor
