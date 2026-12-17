/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:13:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalObstruction
public import CatLib.FusionCategory.Witt.ProductPositivity
public import CatLib.FusionCategory.Witt.Product
public import CatLib.FusionCategory.Frobenius.DeligneSpherical

/-! # Pivotal charges of complementary braided factors

For any pivotal structure on `Z ≃ X ⊠ Y` the balancing restricts to both
factors. The squared norms and the twist scalars both multiply on simple
pairs, so the normalized charges multiply without a positivity assumption
on the pivotal structures.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The intrinsic dimension is positive real for any choice of comparisons. -/
theorem categoricalDimOfIso_positive_real
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ r : ℝ, 0 < r ∧ categoricalDimOfIso ℂ s = (r : ℂ) :=
  (categoricalDimOfIso_totallyPositive ℂ s).choose_spec (algebraicClosure ℚ ℂ).val

variable [BraidedCategory C] (p : PivotalStructure C)

/-- Braiding reversal conjugates the charge of a given pivot. -/
theorem FusionCenter.pivotalCentralCharge_reverse :
    let z := pivotalCentralCharge p
    letI := reverseBraiding C
    pivotalCentralCharge p = conj z := by
  let := SimpleClass.fintype ℂ C
  let t := balancedTwistScalar ℂ (pivotalBraidingTwist p)
  let d (a : PivotalSide) (i : SimpleClass C) := a.dim ℂ p i.rep
  dsimp only [pivotalCentralCharge]
  rw [map_div₀, Complex.conj_ofReal]
  apply congrArg (· / _)
  unfold pivotalGaussSum
  simp_rw [squaredNorm_pivotal]
  change (∑ i : SimpleClass C, d .left i * d .right i * reversePivotalTwistScalar ℂ p i) =
    conj (∑ i : SimpleClass C, d .left i * d .right i * t i)
  rw [← Equiv.sum_comp ((fusionDualClass_involutive (C := C) ℂ).toPerm _), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Involutive.coe_toPerm, d, PivotalSide.dim_dualClass,
    reversePivotalTwistScalar_eq, fusionDualClass_involutive ℂ _, map_mul,
    PivotalSide.conj_dim, ← Complex.inv_eq_conj (Vafa.balancedTwist_norm_one _ i), t]

end

namespace Witt
open DeligneTensorProduct
attribute [local instance] fusionProductCategory
variable {X Y Z : Model ℂ}

namespace Product
variable (w : Product X Y Z) (t : BraidingTwist Z.C)

/-- The pivotal structure determined by the balancing on the first factor. -/
def leftPivot : PivotalStructure X.C :=
  letI := w.ff.full
  letI := w.ff.faithful
  (t.pullback w.F).toPivotal

/-- The pivotal structure determined by the balancing on the second factor. -/
def rightPivot : PivotalStructure Y.C :=
  letI := w.gg.full
  letI := w.gg.faithful
  (t.pullback w.G).toPivotal

private theorem map_twist {A B : Model ℂ} (r : BraidingTwist B.C) (F : A.C ⥤ B.C)
    [F.Linear ℂ] [F.Braided] [F.Full] [F.Faithful] (i : SimpleClass A.C) :
    r.θ.hom.app (F.obj i.rep) =
      balancedTwistScalar ℂ (pivotalBraidingTwist (r.pullback F).toPivotal) i • 𝟙 _ := by
  rw [pivotalBraidingTwist_toPivotal, ← BraidingTwist.map_pullback r F, ← balancedTwistScalar_smul_id ℂ,
    F.map_smul]
  exact congrArg (balancedTwistScalar ℂ (r.pullback F) i • ·) (F.map_id i.rep)

/-- Twists multiply on simple pairs because the two embeddings centralize each other. -/
theorem balancedTwist_at_pair (i : SimpleClass X.C) (j : SimpleClass Y.C) (l : SimpleClass Z.C)
    (e : l.rep ≅ w.F.obj i.rep ⊗ w.G.obj j.rep) :
    balancedTwistScalar ℂ t l =
      balancedTwistScalar ℂ (pivotalBraidingTwist (w.leftPivot t)) i *
      balancedTwistScalar ℂ (pivotalBraidingTwist (w.rightPivot t)) j := by
  let := w.ff.full
  let := w.ff.faithful
  let := w.gg.full
  let := w.gg.faithful
  let a := balancedTwistScalar ℂ (pivotalBraidingTwist (w.leftPivot t)) i
  let b := balancedTwistScalar ℂ (pivotalBraidingTwist (w.rightPivot t)) j
  have ha : t.θ.hom.app (w.F.obj i.rep) = a • 𝟙 _ := map_twist t w.F i
  have hb : t.θ.hom.app (w.G.obj j.rep) = b • 𝟙 _ := map_twist t w.G j
  have cm := (w.centralizer _).mp (w.G.obj_mem_essImage j.rep) i.rep
  have ht : t.θ.hom.app (w.F.obj i.rep ⊗ w.G.obj j.rep) = (a * b) • 𝟙 _ := by
    rw [t.tensor, show (doubleBraiding _ _).hom = 𝟙 _ from cm, Category.id_comp, ha, hb]
    simp [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, mul_smul]
    exact smul_comm ..
  have nat := t.θ.hom.naturality e.hom
  change e.hom ≫ t.θ.hom.app _ = t.θ.hom.app l.rep ≫ e.hom at nat
  rw [ht, ← balancedTwistScalar_smul_id ℂ t l, Linear.smul_comp, Linear.comp_smul] at nat
  simp only [Functor.id_obj, Category.comp_id, Category.id_comp] at nat
  exact smul_left_injective ℂ (fun h => id_nonzero l.rep (by simpa [h] using e.hom_inv_id.symm)) nat.symm

/-- The mixed Gauss sum factors for arbitrary pivots. -/
theorem pivotalGaussSum_mul (p : PivotalStructure Z.C) :
    pivotalGaussSum p = pivotalGaussSum (w.leftPivot (pivotalBraidingTwist p)) *
      pivotalGaussSum (w.rightPivot (pivotalBraidingTwist p)) := by
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ Z.C
  let r := w.leftPivot (pivotalBraidingTwist p)
  let s := w.rightPivot (pivotalBraidingTwist p)
  unfold pivotalGaussSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply w.sum_simples
  intro i j l e
  rw [w.balancedTwist_at_pair _ i j l e, w.squaredNorm_pair i j l e
    (r.iso.app i.rep) (s.iso.app j.rep)]
  exact mul_mul_mul_comm _ _ _ _

/-- The pivotal charges of the two restrictions multiply to the original charge. -/
theorem pivotalCentralCharge_mul (p : PivotalStructure Z.C) :
    pivotalCentralCharge p = pivotalCentralCharge (w.leftPivot (pivotalBraidingTwist p)) *
      pivotalCentralCharge (w.rightPivot (pivotalBraidingTwist p)) := by
  let r := w.leftPivot (pivotalBraidingTwist p)
  let s := w.rightPivot (pivotalBraidingTwist p)
  let a := fun i : SimpleClass X.C => r.iso.app i.rep
  let b := fun i : SimpleClass Y.C => s.iso.app i.rep
  obtain ⟨x, hx, ex⟩ := categoricalDimOfIso_positive_real a
  obtain ⟨y, _, ey⟩ := categoricalDimOfIso_positive_real b
  unfold pivotalCentralCharge
  rw [w.pivotalGaussSum_mul, w.categoricalDimOfIso_mul a b, div_mul_div_comm,
    ex, ey, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    Real.sqrt_mul hx.le, Complex.ofReal_mul]

include w in
/-- If each factor has at most one pivot then any pivot restricts to the
specified pair, so its charge is the product of their charges. -/
theorem pivotalCentralCharge_eq_mul [Subsingleton (PivotalStructure X.C)]
    [Subsingleton (PivotalStructure Y.C)] (p : PivotalStructure X.C)
    (q : PivotalStructure Y.C) (r : PivotalStructure Z.C) :
    pivotalCentralCharge r = pivotalCentralCharge p * pivotalCentralCharge q := by
  rw [w.pivotalCentralCharge_mul r, Subsingleton.elim (w.leftPivot _) p,
    Subsingleton.elim (w.rightPivot _) q]

end Product

/-- Spherical structures on both factors induce one on the matrix Deligne product. -/
theorem Model.admitsSpherical_tensor (h : AdmitsSphericalStructure X.C)
    (g : AdmitsSphericalStructure Y.C) : AdmitsSphericalStructure (X.tensor Y).C := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨_, Frobenius.productPivotal_spherical ℂ (ofFusion ℂ X.C Y.C) p q hp hq⟩

end Witt
end CatLib
