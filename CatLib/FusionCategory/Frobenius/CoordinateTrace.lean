/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:24:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockDescent
public import CatLib.FusionCategory.Frobenius.LocalTrace

/-! # From lifted word maps to the local trace test

The bound on the closing operation and the exact norm laws in §8 of
Hexagon 2612.01644v2 follow from the block estimates in §6. For the
expansion of the iterated action it suffices to clear one denominator
in the source, independently of the exponent and the number of terms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField Limits
open scoped NNReal CategoryTheory.Prod

attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts

section Closing
variable {k : Type*} [Field k] {E : Type*} [Category* E] [FusionCategory k E]
    {A P Q X : E} {Word : E → Prop} {r : PivotalStructure E}
    {s : WordMoves Word} {w : AbsoluteValue k ℝ≥0}

/-- Insert a functional between the two exterior strands. Both maps
may include the coherence isomorphisms of the product presentation. -/
def surround (insert : A ⟶ P ⊗ (X ⊗ Q)) (remove : P ⊗ ((𝟙_ E) ⊗ Q) ⟶ A)
    (R : X ⟶ 𝟙_ E) : End A :=
  End.of (insert ≫ P ◁ (R ▷ Q) ≫ remove)

theorem WordCoordinates.surround_le (t : WordCoordinates s r w)
    (ha : Word A) (hp : Word P) (hq : Word Q) (hx : Word X)
    {insert : A ⟶ P ⊗ (X ⊗ Q)} {remove : P ⊗ ((𝟙_ E) ⊗ Q) ⟶ A}
    (hi : s.good insert) (hr : s.good remove) (R : X ⟶ 𝟙_ E) :
    t.norm.size (surround insert remove R).asHom ≤ t.norm.size R := by
  have hxq := s.tensor hx hq
  have huq := s.tensor s.unit hq
  refine (t.norm.comp_le ha (s.tensor hp hxq) ha insert (P ◁ (R ▷ Q) ≫ remove)).trans
    ((mul_le_of_le_one_left bot_le (t.norm_good hi)).trans ?_)
  refine (t.norm.comp_le (s.tensor hp hxq) (s.tensor hp huq) ha _ _).trans
    ((mul_le_of_le_one_right bot_le (t.norm_good hr)).trans ?_)
  rw [← id_tensorHom, ← tensorHom_id, t.norm.tensor_eq hp hp hxq huq,
    t.norm.tensor_eq hx s.unit hq hq]
  exact (mul_le_of_le_one_left bot_le (t.norm.id_le hp)).trans
    (mul_le_of_le_one_right bot_le (t.norm.id_le hq))

end Closing

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    (p : PivotalStructure C) (V : C) (D : ℂ) (w : AbsoluteValue ℂ ℝ≥0)

variable {E : Type 1} [Category.{0} E] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    {r : PivotalStructure E} {Word : E → Prop} {s : WordMoves Word} (t : WordCoordinates s r w)
local notation "J" => T.tensor.obj

/-- A sufficient local test for each exceptional place. The inputs
include the scalar lifting and the representing object identities.
No normalized norm or bound on the diagonal powers is an input. -/
theorem hasContractiveDiagonal_of_coordinates
    (hL : ∀ (X : C) [Simple X],
      pivotalDimension ℂ r ((J).obj (X, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension ℂ p X)
    (hR : ∀ (Y : C) [Simple Y],
      pivotalDimension ℂ r ((J).obj (𝟙_ C, mop Y)) = pivotalDimension ℂ p Y)
    (sums : ∀ {m : ℕ} (U : Fin m → E), (∀ j, Word (U j)) → Word (⨁ U))
    (incl : ∀ {m : ℕ} (U : Fin m → E), (∀ j, Word (U j)) → ∀ j, s.good (biproduct.ι U j))
    (proj : ∀ {m : ℕ} (U : Fin m → E), (∀ j, Word (U j)) → ∀ j, s.good (biproduct.π U j))
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a)
    (hV : Word ((J).obj (V, mop V))) {X W B : E} (hX : Word X) (hW : Word W)
    (hl : t.norm.HasScalarLifts B) (dim : pivotalDimension ℂ r B = D)
    (L : X ⊗ B ⟶ B) (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B)
    {ι : Type*} [Fintype ι] (Z : ι → E) (hZ : ∀ j, Word (Z j)) (F : ∀ j, Z j ⟶ W)
    (z : ℂ) (hz : z ≠ 0) (hd : ∀ m : ℕ, 0 < m → ∃ (n : ℕ) (j : Fin n → ι)
      (g : ∀ a, actionWord X W m ⟶ Z (j a)),
      (∀ a, s.good (z • g a)) ∧ iteratedAction L π m ≫ i = ∑ a, g a ≫ F (j a))
    {P Q : E} (hP : Word P) (hQ : Word Q)
    (insert : (J).obj (V, mop V) ⟶ P ⊗ (X ⊗ Q))
    (remove : P ⊗ ((𝟙_ E) ⊗ Q) ⟶ (J).obj (V, mop V))
    (hin : s.good insert) (hout : s.good remove)
    (test : (V ⟶ V) → (V ⟶ V) → (𝟙_ E ⟶ X))
    (pair : ∀ R a b, test a b ≫ R =
      comparisonTrace ℂ r.iso _ ((J).map (a ×ₘ b.mop) ≫ (surround insert remove R).asHom) • 𝟙 (𝟙_ E))
    (act : ∀ a b, (λ_ B).inv ≫ test a b ▷ B ≫ L = comparisonTrace ℂ p.iso V (a ≫ b) • 𝟙 B) :
    HasContractiveDiagonal p V D w := by
  refine hasContractiveDiagonal_of_expansion p V D w T t.norm hL hR
    (t.sums sums incl proj) v hw t.norm_scalar hV hX hW hl dim L π i hi Z hZ F
    (1 / w z) ?_ (surround insert remove) (t.surround_le hV hP hQ hX hin hout) test pair act
  intro m hm
  obtain ⟨n, j, g, hg, eq⟩ := hd m hm
  refine ⟨n, j, g, fun a ↦ ?_, eq⟩
  have word (d : ℕ) : Word (actionWord X W d) := by
    induction d with
    | zero => exact hW
    | succ _ ih => exact s.tensor hX ih
  have h := t.norm_good (hg a)
  rw [t.norm_scalar (word m) (hZ (j a))] at h
  exact (le_div_iff₀' (w.pos hz)).mpr h

end CatLib.Frobenius
