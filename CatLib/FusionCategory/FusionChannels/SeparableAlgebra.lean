/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:30:07 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Algebra
public import CatLib.FusionCategory.Frobenius.ConnectedQuotient

/-! # Separability from nonzero pairings of homogeneous components

A nonzero right ideal contains a nonzero homogeneous vector. If
each such component pairs nontrivially into the vacuum, this puts
the unit into the ideal and proves simplicity of the regular module.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionChannels
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {N : FusionChannels I}

omit [Fintype I] in
/-- Evaluation on the canonical basis vector of a line. -/
def lineEvaluation (X : GradedVec k I) (a : I) :
    (GradedVec.line k a ⟶ X) ≃ₗ[k] Fiber X a where
  toFun f := component f a (lineOne a)
  invFun x := hom fun i => if h : i = a then by
    subst i
    exact (LinearMap.proj ⟨rfl⟩).smulRight x
    else 0
  left_inv f := by
    apply from_line_ext
    simp only [component_hom]
    exact one_smul k _
  right_inv x := by
    simp only [component_hom]
    exact one_smul k _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Multiplication
variable (P : N.Multiplication k)

theorem multiplicity (i : I) :
    Module.finrank k (GradedVec.line k i ⟶ P.space) = if i ∈ P.supp then 1 else 0 := by
  rw [(lineEvaluation P.space i).finrank_eq]
  change Module.finrank k (PLift (i ∈ P.supp) → k) = _
  rw [Module.finrank_pi]
  by_cases hi : i ∈ P.supp <;> simp [hi]

theorem connected : Module.finrank k (N.tensorUnit k ⟶ P.space) = 1 :=
  (P.multiplicity N.unit).trans (ite_eq_left P.vacuum)

private theorem unit_in_ideal
    (pair : ∀ i ∈ P.supp, ∃ j, P.m i j N.unit ≠ 0)
    {Y : GradedVec k I} (f : Y ⟶ P.space) (nf : f ≠ 0)
    (g : N.tensor Y P.space ⟶ Y) (hg : g ≫ f = N.tensorHom f (𝟙 _) ≫ P.product) :
    ∃ u : N.tensorUnit k ⟶ Y, u ≫ f = P.unit := by
  obtain ⟨i,x,hx⟩ : ∃ i x, P.coeff i (component f i x) ≠ 0 := by
    by_contra! h
    apply nf
    apply hom_ext
    intro i
    apply LinearMap.ext
    intro x
    apply P.coeff_injective
    exact (h i x).trans (map_zero (P.coeff i)).symm
  have hi : i ∈ P.supp := by
    by_contra h
    exact hx (by simp [coeff,h])
  obtain ⟨j,nj⟩ := pair i hi
  have hj := (P.support nj).2.1
  let t := N.pure Y P.space i j N.unit x (P.vec j)
  let y := component g N.unit t
  let r := P.coeff N.unit (component f N.unit y)
  have nr : r ≠ 0 := by
    change P.coeff N.unit (component (g ≫ f) N.unit t) ≠ 0
    dsimp only [t]
    rw [hg,component_comp,tensorHom_pure,P.product_pure,component_id,P.coeff_vec hj,_root_.mul_one]
    exact mul_ne_zero hx nj
  let e := lineEvaluation Y N.unit
  refine ⟨e.symm (r⁻¹ • y),?_⟩
  apply from_line_ext
  apply P.coeff_injective
  rw [component_comp,P.unit_vec]
  change P.coeff N.unit (component f N.unit (e (e.symm _))) = 1
  rw [e.apply_symm_apply,map_smul,map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ nr

variable (A : N.Recoupling k) (h : P.Associative A)

theorem separable [IsAlgClosed k] [CharZero k] [RigidCategory A.Space]
    (pair : ∀ i ∈ P.supp, ∃ j, P.m i j N.unit ≠ 0) :
    IsSeparableAlgebraObject (P.algebra A h).X := by
  let : FusionCategory k A.Space := .ofExisting k A.Space
  let Q := P.algebra A h
  suffices Simple (RightModules.regular Q.X) from Frobenius.separable_of_simple_regular k Q.X
  have n : 𝟙 Q.X ≠ 0 := by
    intro z
    have w : Subsingleton (𝟙_ A.Space ⟶ Q.X) := ⟨fun f g => by
      rw [← Category.comp_id f,← Category.comp_id g,z,Limits.comp_zero,Limits.comp_zero]⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R:=k) (M:=𝟙_ A.Space ⟶ Q.X)).symm.trans
      P.connected)
  apply Frobenius.SimpleQuotient.regular_simple k Q.X n
  rintro Y f _ nf ⟨g,hg⟩
  obtain ⟨u,hu⟩ : ∃ u : 𝟙_ A.Space ⟶ Y, u ≫ f = η[Q.X] := P.unit_in_ideal pair f nf g hg
  have w : (u ▷ Q.X ≫ g) ≫ f = (λ_ Q.X).hom := by
    rw [Category.assoc,hg,← comp_whiskerRight_assoc,hu,MonObj.one_mul]
  exact epi_of_epi_fac w

end Multiplication
end CatLib.FusionChannels
