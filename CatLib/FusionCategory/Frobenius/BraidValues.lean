/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:17:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidPadding
public import CatLib.FusionCategory.Frobenius.ColoredBraid
public import CatLib.FusionCategory.Frobenius.Tangle
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # Framed colored braid values

Use the color-preserving summand of a single power of a biproduct.
Framings contribute powers of the twist units. The spectral input can
be restricted to unit-source characters in cofinally many degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
open ArtinBraid Limits ColoredBraid
variable [IsAlgClosed k] (r : RibbonStructure C)

theorem colored_closure_isIntegral (h : MonochromaticBraidSpectrum k C)
    {I : Type*} (A : I → C) [HasBiproduct A] {n : ℕ} (u : Fin n → I) (b : stabilizer u) :
    IsIntegral ℤ (ribbonTrace k r (word A u) (coloredMove A u b)) := by
  have hi := ribbonTrace_pow_isIntegral_of_integral_eigenvalues k r (End.of (coloredMove A u b))
    (fun i _ hx => eigenvalue_isIntegral u k A i.rep h b hx) 1
  rw [pow_one] at hi
  exact hi

variable (k) in
def braidValues : Subring k :=
  Subring.closure {x | IsOfFinOrder x ∨ ∃ (m : ℕ) (A : Fin m → C) (_ : HasBiproduct A)
    (n : ℕ) (u : Fin n → Fin m) (b : stabilizer u),
    x = ribbonTrace k r (word A u) (coloredMove A u b)}

omit [IsAlgClosed k] in
theorem colored_mem {m : ℕ} (A : Fin m → C) [HasBiproduct A]
    {n : ℕ} (u : Fin n → Fin m) (b : stabilizer u) :
    ribbonTrace k r (word A u) (coloredMove A u b) ∈ braidValues k r :=
  Subring.subset_closure (Or.inr ⟨m,A,_,n,u,b,rfl⟩)

theorem framing_mem [Fintype (SimpleClass C)] (i : SimpleClass C) (z : ℤ) :
    ((Vafa.twistUnit k r i ^ z : kˣ) : k) ∈ braidValues k r := by
  apply Subring.subset_closure
  exact Or.inl (Units.isOfFinOrder_val.mpr ((Vafa.twistUnit_isOfFinOrder k r i).zpow))

theorem braidValues_integral (h : MonochromaticBraidSpectrum k C) :
    braidValues k r ≤ (integralClosure ℤ k).toSubring := by
  apply Subring.closure_le.mpr
  intro x hx
  change IsIntegral ℤ x
  rcases hx with hx | ⟨m,A,_,n,u,b,rfl⟩
  · obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    exact IsIntegral.of_pow hn (by rw [e]; exact isIntegral_one)
  · exact colored_closure_isIntegral r h A u b

variable (k) in
def BraidExpansion (R : ExtraArrows C) :=
  ∀ f : 𝟙_ C ⟶ 𝟙_ C, Tangle r.toBraidingTwist.toPivotal R .one .one f →
    (TensorCategory.unitEndEquiv C k).symm (End.of f) ∈ braidValues k r

theorem integral_links_of_characters [CharZero k] {R : ExtraArrows C}
    (ha : BraidExpansion k r R) (hc : HighUnitBraidCharacters k C) :
    IntegralLinks k r.toBraidingTwist.toPivotal R :=
  fun f hf => braidValues_integral r ((highUnitBraidCharacters_iff k).mp hc) (ha f hf)

end CatLib.Frobenius.Contraction
