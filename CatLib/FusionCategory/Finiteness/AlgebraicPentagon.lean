/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:32:55 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.AssociatorFrames
public import CatLib.FusionCategory.Finiteness.PentagonOrbit

/-! # Descent of the pentagon equations on arbitrary multifusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory MonoidalPreadditive Semisimple AlgebraicFrame
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type*} [Category* C] [MultifusionCategory k C] (D : TensorFrames k C)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k (AssociatorCochain C))

/-- In the simple tree bases the long path has algebraic cubic coefficients,
and the short path has algebraic quadratic coefficients. Any specialization
preserving algebraic polynomial identities therefore preserves the pentagon. -/
theorem specialize_pentagon (hb : ∀ i, AlgebraicTriple D (b i))
    (x : TensorGauge.Locus C) (z : ι → k)
    (hz : ∀ p : MvPolynomial ι (algebraicClosure ℚ k),
      aeval (fun i => b.coord i x.val) p = 0 → aeval z p = 0) :
    Pentagon C (∑ i, z i • b i) := by
  intro W X Y Z
  let A (U : C) := (AlgebraicFrame.nonempty (k := k)
    (IsMultifusionCategory.semisimple (k := k) U)).some
  let S := (((A W).tensor D (A X)).tensor D (A Y)).tensor D (A Z)
  let T := (A W).tensor D ((A X).tensor D ((A Y).tensor D (A Z)))
  let L (i j l : ι) := (b i).atTriple W X Y ▷ Z ≫
    (b j).atTriple W (X ⊗ Y) Z ≫ W ◁ (b l).atTriple X Y Z
  let R (i j : ι) := (b i).atTriple (W ⊗ X) Y Z ≫ (b j).atTriple W X (Y ⊗ Z)
  have hL (i j l : ι) : S.Defined T (L i j l) := by
    unfold L
    rw [← tensorHom_id, ← id_tensorHom]
    exact ((hb i (A W) (A X) (A Y)).tensor D (A Z).defined_id).comp
      ((hb j (A W) ((A X).tensor D (A Y)) (A Z)).comp
        ((A W).defined_id.tensor D (hb l (A X) (A Y) (A Z))))
  have hR (i j : ι) : S.Defined T (R i j) :=
    (hb i ((A W).tensor D (A X)) (A Y) (A Z)).comp
      (hb j (A W) (A X) ((A Y).tensor D (A Z)))
  apply sub_eq_zero.mp
  apply S.separate T
  intro f hf
  let p : MvPolynomial ι (algebraicClosure ℚ k) :=
    (∑ i, ∑ j, ∑ l, MvPolynomial.X i * (MvPolynomial.X j *
      (MvPolynomial.X l * MvPolynomial.C ⟨f (L l j i), hf _ (hL l j i)⟩))) -
    ∑ i, ∑ j, MvPolynomial.X i * (MvPolynomial.X j * MvPolynomial.C ⟨f (R j i), hf _ (hR j i)⟩)
  let a (t : ι → k) := ∑ i, t i • b i
  have et (t : ι → k) (U V J : C) :
      (a t).atTriple U V J = ∑ i, t i • (b i).atTriple U V J := by
    change evalThree k U V J (∑ i, t i • b i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_smul _ _ _)
  have ev (t : ι → k) : aeval t p =
      f ((a t).atTriple W X Y ▷ Z ≫ (a t).atTriple W (X ⊗ Y) Z ≫ W ◁ (a t).atTriple X Y Z -
        (a t).atTriple (W ⊗ X) Y Z ≫ (a t).atTriple W X (Y ⊗ Z)) := by
    simp only [et, p, L, R, map_sub, map_sum, map_mul, aeval_X, aeval_C, sum_whiskerRight,
      whiskerLeft_sum, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.comp_smul, Linear.smul_comp,
      map_smul, smul_eq_mul, Finset.mul_sum]
    rfl
  refine (ev z).symm.trans (hz p ?_)
  rw [ev]
  simp only [a, Module.Basis.coord_apply, b.sum_repr, x.property W X Y Z, sub_self, map_zero]

universe u

/-- For arbitrary multifusion categories and arbitrary simple decompositions
of binary products there is one gauge making all associator entries algebraic.
The tensor unit need not be simple and the category need not be connected. -/
theorem exists_algebraic_gauge {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [MultifusionCategory k C] (D : TensorFrames k C) :
    ∃ g : TensorGauge C, AlgebraicTriple D g.cochain := by
  classical
  have := finite_associatorCochain k C
  have h := (spanning_algebraicTriple D).span
  let b := Module.Basis.ofSpan h
  have hb : ∀ i, AlgebraicTriple D (b i) := fun i =>
    Module.Basis.ofSpan_subset h (Set.mem_range_self i)
  let := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨K, nf, g, hg⟩ := TensorGauge.exists_numberField_cochain k C b
    (specialize_pentagon D b hb)
  refine ⟨g, ?_⟩
  intro X Y Z A B E
  have eq : g.cochain.atTriple X Y Z =
      ∑ i, b.coord i g.cochain • (b i).atTriple X Y Z := by
    conv_lhs => change evalThree k X Y Z g.cochain; rw [← b.sum_repr g.cochain, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [eq]
  apply defined_sum
  intro i
  apply (hb i A B E).smul
  exact le_algebraicClosure ℚ k K (hg i)

end CatLib.DavydovYetter
