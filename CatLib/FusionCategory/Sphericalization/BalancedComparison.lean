/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:55:48 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.Rigid
public import CatLib.TensorCategory.Pivotal.BalancedTrace
public import CatLib.FusionCategory.Dimension.GlobalDimension

/-! # Balanced double-dual comparisons for dual pairs

To choose the sign on a dual pair, select one square root for each scalar
squared norm, with the root of one fixed to one. The trace of the chosen
comparison determines its sign. Duality preserves the resulting choice.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib CatLib.FusionCenter
namespace CatLib.BalancedCover
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Use the nonnegative root on nonnegative reals and a fixed root elsewhere. -/
def root (z : ℂ) : ℂ := if z.im = 0 ∧ 0 ≤ z.re then (Real.sqrt z.re : ℂ)
  else (IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)).choose

private theorem root_sq (z : ℂ) : root z ^ 2 = z := by
  unfold root
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h.2]
    apply Complex.ext <;> simp [h.1]
  · exact (IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)).choose_spec

/-- On a simple object the quantum trace determines a comparison with its double dual. -/
theorem lift_eq_of_trace_eq {X : C} [Simple X] (f g : X ≅ (doubleDual C).obj X)
    (h : quantumDimension ℂ f.hom = quantumDimension ℂ g.hom) : f.hom = g.hom := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (f.hom ≫ g.inv)
  have hf : c • g.hom = f.hom := by simpa [Linear.smul_comp] using hc =≫ g.hom
  have hd : c * quantumDimension ℂ g.hom = 1 * quantumDimension ℂ g.hom := by
    calc
      _ = quantumDimension ℂ (c • g.hom) := (map_smul (quantumDimensionLinear ℂ _) c g.hom).symm
      _ = _ := by rw [hf,h,one_mul]
  simpa [mul_right_cancel₀ (simple_quantumDimension_ne_zero ℂ g) hd] using hf.symm

variable [Fintype (SimpleClass C)]

private theorem normalized_representative (i : SimpleClass C) :
    ∃ s : i.rep ≅ (doubleDual C).obj i.rep, Balanced s ∧
      quantumDimension ℂ s.hom = root ((quantumDimension ℂ s.hom)^2) := by
  classical
  obtain ⟨s, hs⟩ := exists_balanced_simple (C := C) ℂ i
  let d := quantumDimension ℂ s.hom
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (root_sq (d^2)) with h | h
  · exact ⟨s,hs,h.symm⟩
  · let t := FusionCenter.scaleIso ℂ s (-1) (by norm_num)
    have tr : quantumDimension ℂ t.hom = -d := by
      change quantumDimensionLinear ℂ _ ((-1 : ℂ) • s.hom) = _
      rw [map_smul]; simp [d]
    have dual : quantumDimension ℂ (rightAdjointMate t.inv) = -d := by
      change quantumDimensionLinear ℂ _ (rightAdjointMate (((-1 : ℂ)⁻¹) • s.inv)) = _
      simp only [inv_neg, inv_one]
      have sm (c : ℂ) : rightAdjointMate (c • s.inv) = c • rightAdjointMate s.inv := by simp [rightAdjointMate]
      rw [sm, map_smul]
      change (-1 : ℂ) * _ = -d
      rw [neg_one_mul]
      exact congrArg Neg.neg (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm hs).symm
    refine ⟨t, (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm.injective (tr.trans dual.symm), ?_⟩
    rw [tr, neg_sq, h]

/-- The normalized choices on simple representatives extend naturally. -/
theorem exists_comparison :
    ∃ p : 𝟭 C ≅ doubleDual C, ∀ i : SimpleClass C, Balanced (p.app i.rep) ∧
      quantumDimension ℂ (p.hom.app i.rep) = root ((quantumDimension ℂ (p.hom.app i.rep))^2) := by
  choose s hs using normalized_representative (C := C)
  obtain ⟨p, hp⟩ := exists_natIso_extending_simples ℂ (F := doubleDual C) s
  exact ⟨p, fun i => by simpa only [show p.app i.rep = s i from Iso.ext (hp i), ← Iso.app_hom] using hs i⟩

/-- A comparison with the double dual whose simple traces use a uniform
choice of square root across dual pairs. -/
def comparison : 𝟭 C ≅ doubleDual C := (exists_comparison (C := C)).choose

private theorem on_rep (i : SimpleClass C) : Balanced (comparison.app i.rep) ∧
    quantumDimension ℂ (comparison.hom.app i.rep) = root ((quantumDimension ℂ (comparison.hom.app i.rep))^2) :=
  (exists_comparison (C := C)).choose_spec i

/-- The normalized trace of every simple representative is a positive real number. -/
theorem positive_rep (i : SimpleClass C) :
    ∃ r : ℝ, 0 < r ∧ quantumDimension ℂ (comparison.hom.app i.rep) = (r : ℂ) := by
  let j := comparison (C := C)
  obtain ⟨u, hu, eq⟩ := squaredNormOfIso_positive (fun i : SimpleClass C => j.app i.rep) i
  rw [squaredNorm_of_balanced ℂ (on_rep i).1] at eq
  change quantumDimension ℂ (comparison.hom.app i.rep) ^ 2 = (u : ℂ) at eq
  refine ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, ?_⟩
  rw [(on_rep i).2, eq]
  simp [root, hu.le]

theorem balanced_simple (X : C) [Simple X] : Balanced ((comparison (C := C)).app X) := by
  let p := comparison (C := C)
  let i := SimpleClass.of X
  let e := SimpleClass.repOfIso X
  have l := quantumDimension_conjugate ℂ e (p.hom.app i.rep) (p.hom.app X) (p.hom.naturality e.hom)
  have right : quantumDimension ℂ (rightAdjointMate (p.inv.app X)) =
      quantumDimension ℂ (rightAdjointMate (p.inv.app i.rep)) := by
    apply quantumDimension_conjugate ℂ (dualIso e)
    have n := congrArg rightAdjointMate (p.inv.naturality e.hom)
    simp only [comp_rightAdjointMate,Functor.id_map] at n
    exact n.symm
  apply (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm.injective
  exact l.symm.trans ((congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (on_rep i).1).trans right.symm)

theorem normalized_simple (X : C) [Simple X] :
    quantumDimension ℂ (comparison.hom.app X) = root ((quantumDimension ℂ (comparison.hom.app X))^2) := by
  let p := comparison (C := C)
  let e := SimpleClass.repOfIso X
  have eq := quantumDimension_conjugate ℂ e (p.hom.app _) (p.hom.app _) (p.hom.naturality e.hom)
  change quantumDimension ℂ (p.hom.app (SimpleClass.of X).rep) = quantumDimension ℂ (p.hom.app X) at eq
  rw [← eq]
  exact (on_rep (SimpleClass.of X)).2

theorem comparison_mate_simple (X : C) [Simple X] :
    (comparison (C := C)).hom.app (Xᘁ : C) = rightAdjointMate (comparison.inv.app X) := by
  let p := comparison (C := C)
  let : Simple (Xᘁ : C) := simple_rightDual ℂ X
  let s := (dualIso (p.app X)).symm
  apply lift_eq_of_trace_eq (X := (Xᘁ : C)) (p.app (Xᘁ : C)) s
  have bs : Balanced s := (balanced_simple X).dual
  have t : quantumDimension ℂ s.hom = quantumDimension ℂ (p.hom.app X) :=
    (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (balanced_simple X)).symm
  have eq := squaredNormOfIso_independent (X := (Xᘁ : C)) ℂ (p.app (Xᘁ : C)) s
  rw [squaredNorm_of_balanced ℂ (balanced_simple (Xᘁ : C)), squaredNorm_of_balanced ℂ bs, t] at eq
  exact (normalized_simple (Xᘁ : C)).trans ((congrArg root eq).trans ((normalized_simple X).symm.trans t.symm))

/-- The resulting comparison has a monoidal square, even on categories with
non-self-dual simple objects. -/
theorem fourthDual_monoidal :
    FourthDualTensorCompatible (SphericalCover.fourthSquare (comparison (C := C))) :=
  fourthSquare_tensorCompatible_of_balanced_simples ℂ comparison fun i => (on_rep i).1

/-- The chosen lift on the unit agrees with the structural double-dual isomorphism. -/
theorem comparison_unit : (comparison (C := C)).hom.app (𝟙_ C) = doubleDualUnit.hom := by
  let U := 𝟙_ C
  let : Simple U := FusionCategory.simpleUnit ℂ
  let p := comparison (C := C)
  let q := selfDualLift (unitRightDual (C := C)).symm
  have qdim : quantumDimension ℂ q.hom = 1 := by
    change (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (leftQuantumTrace doubleDualUnit.hom) = 1
    rw [leftQuantumTrace_doubleDualUnit,map_one]
  have eq := squaredNormOfIso_independent (X := U) ℂ (p.app U) q
  rw [squaredNorm_of_balanced ℂ (balanced_simple U), squaredNorm_selfDualLift, qdim, one_pow] at eq
  apply lift_eq_of_trace_eq (X := U) (p.app U) q
  change quantumDimension ℂ (comparison.hom.app U) = quantumDimension ℂ q.hom
  change quantumDimension ℂ (comparison.hom.app U) ^ 2 = 1 at eq
  rw [qdim, normalized_simple U, eq]
  simp [root]

/-- The mate relation holds on all finite direct sums, including objects
whose simple constituents occur in distinct duality orbits. -/
theorem comparison_mate (X : C) :
    (comparison (C := C)).hom.app (Xᘁ : C) = rightAdjointMate (comparison.inv.app X) := by
  classical
  let p := comparison (C := C)
  obtain ⟨n, J, ⟨e⟩⟩ := exists_rep_decomposition ℂ X
  let V (i : Fin n) := (J i).rep
  let a (i : Fin n) := biproduct.ι V i ≫ e.inv
  let b (i : Fin n) := e.hom ≫ biproduct.π V i
  have total : ∑ i, b i ≫ a i = 𝟙 X := by
    simp only [a,b,Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]
    rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp,e.hom_inv_id]
  have dual := congrArg rightAdjointMate total
  rw [rightMate_sum, rightAdjointMate_id] at dual
  simp only [comp_rightAdjointMate] at dual
  have move (i : Fin n) : (b i)ᘁ ≫ p.hom.app (Xᘁ : C) =
      (b i)ᘁ ≫ rightAdjointMate (p.inv.app X) := by
    have n₁ := p.hom.naturality ((b i)ᘁ)
    change (b i)ᘁ ≫ p.hom.app (Xᘁ : C) = p.hom.app ((V i)ᘁ : C) ≫ _ at n₁
    have n₂ := congrArg rightAdjointMate (p.inv.naturality (b i))
    simp only [comp_rightAdjointMate] at n₂
    rw [n₁, show p.hom.app ((V i)ᘁ : C) = _ from comparison_mate_simple (V i)]
    exact n₂
  calc
    _ = (∑ i, (a i)ᘁ ≫ (b i)ᘁ) ≫ p.hom.app (Xᘁ : C) := by rw [dual,Category.id_comp]
    _ = (∑ i, (a i)ᘁ ≫ (b i)ᘁ) ≫ rightAdjointMate (p.inv.app X) := by
      simp only [Preadditive.sum_comp,Category.assoc,move]
    _ = _ := by rw [dual,Category.id_comp]

end CatLib.BalancedCover

-- Historical declaration names used by the paper readers.
namespace CatLib.RankFour.DualPairCover
export CatLib.BalancedCover (root exists_comparison comparison positive_rep balanced_simple
  normalized_simple comparison_mate_simple fourthDual_monoidal comparison_unit
  comparison_mate)
end CatLib.RankFour.DualPairCover
