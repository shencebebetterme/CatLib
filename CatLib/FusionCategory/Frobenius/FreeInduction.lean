/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:25:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension
public import CatLib.FusionCategory.Frobenius.Statements

/-! # Frobenius quotients on free equivariant orbits

An orbit with trivial stabilizer induces a simple. Its squared norm
gains exactly the square of the group order, cancelling the change of
global dimension. If the orbit contains its dual the induced simple
is self-dual. The category need not have a pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory Limits EquivariantObject CategoricalGroupAction FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {G C : Type*} [Group G] [Fintype G] [Category* C] [FusionCategory ℂ C]
    [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] [NeZero (Fintype.card G : ℂ)]
local notation "E" => EquivariantObject G C
local notation "F" => EquivariantObject.induction G C

theorem simple_induction (X : C) [Simple X]
    (free : ∀ g : G, Nonempty ((act C g).obj X ≅ X) → g = 1) :
    Simple ((F).obj X) := by
  apply (IsMultifusionCategory.semisimple (k := ℂ) _).simple_of_end_finrank_one ℂ
  rw [hom_induction_finrank ℂ]
  change Module.finrank ℂ ((⨁ orbit G X) ⟶ X) = 1
  rw [(biproductHomLinearEquiv ℂ (orbit G X) X).finrank_eq,Module.finrank_pi_fintype,
    Finset.sum_eq_single (1 : G)]
  · let := simple_obj (act C (1 : G)) X
    change Module.finrank ℂ ((act C (1 : G)).obj X ⟶ X) = 1
    rw [finrank_hom_simple_simple ℂ,ite_eq_left ⟨(oneIso G C).app X⟩]
  · intro g _ h
    let := simple_obj (act C g) X
    change Module.finrank ℂ ((act C g).obj X ⟶ X) = 0
    rw [finrank_hom_simple_simple ℂ,ite_eq_right (fun e => h (free g e))]
  · simp

theorem selfDual_induction (X : C) [Simple X] (g : G) [Simple ((F).obj X)]
    (e : X ≅ ((act C g).obj X)ᘁ) : Nonempty ((F).obj X ≅ ((F).obj X)ᘁ) := by
  let Y := (F).obj X
  let := simple_rightDual ℂ Y
  have dim : 0 < Module.finrank ℂ (Y ⟶ (Yᘁ : E)) := by
    rw [induction_hom_finrank ℂ]
    change 0 < Module.finrank ℂ (X ⟶ ((⨁ orbit G X)ᘁ : C))
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨e.hom ≫ (biproduct.π (orbit G X) g)ᘁ,?_⟩
    intro zero
    have t := congrArg (· ≫ (biproduct.ι (orbit G X) g)ᘁ) zero
    rw [Category.assoc,← comp_rightAdjointMate,biproduct.ι_π_self,rightAdjointMate_id,
      Category.comp_id,zero_comp] at t
    exact id_nonzero X (by rw [← e.hom_inv_id,t,zero_comp])
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp dim
  let := (isIso_iff_nonzero f).mpr hf
  exact ⟨asIso f⟩

theorem norm_induction (X : C) [Simple X] [Simple ((F).obj X)]
    (u : X ≅ (doubleDual C).obj X) (v : (F).obj X ≅ (doubleDual E).obj ((F).obj X)) :
    squaredNormOfIso ℂ v = (Fintype.card G : ℂ) ^ 2 * squaredNormOfIso ℂ u := by
  obtain ⟨p, norm⟩ := exists_normalized_comparison (C := C) ℂ
  let P := liftNormalizedComparison (G := G) ℂ p norm
  let Y := (F).obj X
  have left : quantumDimension ℂ (P.hom.app Y) = (Fintype.card G : ℂ) := by
    rw [← quantumDimension_forget ℂ]
    change quantumDimension ℂ (p.hom.app (⨁ orbit G X)) = _
    let := SimpleClass.fintype ℂ C
    let (g : G) : Simple (orbit G X g) := simple_obj (act C g) X
    have mult (i : SimpleClass C) : Module.finrank ℂ (i.rep ⟶ ⨁ orbit G X) =
        ∑ g, Module.finrank ℂ (i.rep ⟶ orbit G X g) := by
      rw [simple_hom_finrank_swap ℂ i.rep,(biproductHomLinearEquiv ℂ (orbit G X) i.rep).finrank_eq,
        Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun g _ => (simple_hom_finrank_swap ℂ i.rep _).symm
    rw [quantumDimension_natural_sum ℂ p]
    simp only [mult,Nat.cast_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← quantumDimension_natural_sum ℂ p,norm]
    simp
  have right : dualComparisonTrace ℂ P Y (𝟙 _) =
      (Fintype.card G : ℂ) * squaredNormOfIso ℂ u := by
    have under : dualComparisonTrace ℂ P Y (𝟙 _) = dualComparisonTrace ℂ p Y.obj (𝟙 _) := by
      rw [dualComparisonTrace_id,dualComparisonTrace_id,← quantumDimension_forget ℂ,rightAdjointMate_hom]
      rfl
    rw [under]
    change dualComparisonTrace ℂ p (⨁ orbit G X) (𝟙 _) = _
    rw [cyclicTrace_decomposition ℂ (dualComparisonTrace ℂ p)
      (fun a b => dualComparisonTrace_cyclic ℂ p a b) (Iso.refl (⨁ orbit G X))]
    have term (g : G) : dualComparisonTrace ℂ p (orbit G X g) (𝟙 _) = squaredNormOfIso ℂ u := by
      let T := act C g
      let := simple_obj T X
      have h := squaredNormOfIso_map ℂ T u (p.app (T.obj X))
      rw [squaredNormOfIso_eq] at h
      change quantumDimension ℂ (p.hom.app (T.obj X)) *
        quantumDimension ℂ (rightAdjointMate (p.inv.app (T.obj X))) = _ at h
      rw [norm,one_mul] at h
      rw [dualComparisonTrace_id]
      exact h
    simp only [term,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [squaredNormOfIso_independent ℂ v (P.app Y)]
  rw [squaredNormOfIso_eq]
  rw [dualComparisonTrace_id] at right
  change quantumDimension ℂ (P.hom.app Y) *
    quantumDimension ℂ (rightAdjointMate (P.inv.app Y)) = _
  rw [left,right,sq,mul_assoc]

end CatLib.Frobenius.DeligneExchange
