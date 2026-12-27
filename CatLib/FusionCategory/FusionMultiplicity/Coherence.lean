/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Associator

/-! # Coherence of multiplicity-indexed recoupling

The scalar pentagon and inverse equations extend from basis paths to
morphisms on arbitrary finite graded vector spaces.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CatLib
open CatLib.FusionChannels
namespace CatLib.FusionMultiplicity.Rules

variable {I : Type z} {M : Type} {k : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
  {N : Rules I M} (A : N.Recoupling k)

/-- Forward and reverse matrices induce mutually inverse maps of graded spaces. -/
def associator (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ≅ N.tensor X (N.tensor Y Z) where
  hom := assocHom A X Y Z
  inv := assocInv A X Y Z
  hom_inv_id := by
    apply N.leftTriple_hom_ext
    intro a b c d e i j x y z
    simp only [component_comp, component_id, assocHom_pure, assocInv_pure, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, A.rows]
    by_cases h : N.allows a b e i ∧ N.allows e c d j
    · simp [leftValid, h.1, h.2, ite_smul]
    · rcases not_and_or.mp h with he | hd <;> simp [leftValid, pure, *]
  inv_hom_id := by
    apply N.rightTriple_hom_ext
    intro a b c d e i j x y z
    simp only [component_comp, component_id, assocInv_pure, assocHom_pure, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, A.columns]
    by_cases h : N.allows b c e i ∧ N.allows a e d j
    · simp [rightValid, h.1, h.2, ite_smul]
    · rcases not_and_or.mp h with he | hd <;> simp [rightValid, pure, *]

theorem associator_naturality {X Y Z X' Y' Z' : GradedVec k I}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    N.tensorHom (N.tensorHom f g) h ≫ assocHom A X' Y' Z' =
      assocHom A X Y Z ≫ N.tensorHom f (N.tensorHom g h) := by
  apply N.leftTriple_hom_ext
  intro a b c d e i j x y z
  simp [assocHom_pure]

private theorem fourfold_hom_ext (W X Y Z : GradedVec k I) {V : GradedVec k I}
    {f g : N.tensor (N.tensor (N.tensor W X) Y) Z ⟶ V}
    (h : ∀ (a b c d e x y : I) (i j m : M) (v : Fiber W a) (w : Fiber X b) (s : Fiber Y c) (t : Fiber Z d),
      component f e (N.pure _ Z y d e m (N.pure _ Y x c y j (N.pure W X a b x i v w) s) t) =
      component g e (N.pure _ Z y d e m (N.pure _ Y x c y j (N.pure W X a b x i v w) s) t)) : f = g := by
  apply N.leftTriple_hom_ext
  intro x c d e y j m vw s t
  let ins := ((N.pure _ Z y d e m).flip t).comp ((N.pure (N.tensor W X) Y x c y j).flip s)
  have eq : (component f e).comp ins = (component g e).comp ins :=
    N.tensor_ext W X x fun a b i _ v w => h a b c d e x y i j m v w s t
  exact DFunLike.congr_fun eq vw

private abbrev Output (I : Type z) (M : Type) := I × M × M × I × M

private def leftOrder : (Path I M × Path I M × Path I M) ≃ Output I M × Path I M × M where
  toFun | (q,(t,v,n),(z,l,m)) => ((z,l,m,t,n),q,v)
  invFun | ((z,l,m,t,n),q,v) => (q,(t,v,n),(z,l,m))
  left_inv _ := rfl
  right_inv _ := rfl

private def rightOrder : (Path I M × Path I M) ≃ Output I M × M where
  toFun | ((z,l,g),(t,m,n)) => ((z,l,m,t,n),g)
  invFun | ((z,l,m,t,n),g) => ((z,l,g),(t,m,n))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] [DecidableEq M] in
private theorem left_reorder {E : Type*} [AddCommMonoid E] (f : Path I M → Path I M → Path I M → E) :
    (∑ q, ∑ s, ∑ w, f q s w) =
      ∑ o : Output I M, ∑ q : Path I M, ∑ v : M,
        f q (o.2.2.2.1,v,o.2.2.2.2) (o.1,o.2.1,o.2.2.1) := by
  let φ (p : Path I M × Path I M × Path I M) := f p.1 p.2.1 p.2.2
  simpa only [Fintype.sum_prod_type, φ, leftOrder, Equiv.coe_fn_symm_mk] using
    ((leftOrder (I := I) (M := M)).symm.sum_comp φ).symm

omit [DecidableEq I] [DecidableEq M] in
private theorem right_reorder {E : Type*} [AddCommMonoid E] (f : Path I M → Path I M → E) :
    (∑ q, ∑ s, f q s) =
      ∑ o : Output I M, ∑ v : M, f (o.1,o.2.1,v) (o.2.2.2.1,o.2.2.1,o.2.2.2.2) := by
  let φ (p : Path I M × Path I M) := f p.1 p.2
  simpa only [Fintype.sum_prod_type, φ, rightOrder, Equiv.coe_fn_symm_mk] using
    ((rightOrder (I := I) (M := M)).symm.sum_comp φ).symm

/-- The associativity pentagon holds after extension from path coefficients
to arbitrary vectors. -/
theorem associator_pentagon (W X Y Z : GradedVec k I) :
    N.tensorHom (assocHom A W X Y) (𝟙 Z) ≫ assocHom A W (N.tensor X Y) Z ≫
      N.tensorHom (𝟙 W) (assocHom A X Y Z) =
    assocHom A (N.tensor W X) Y Z ≫ assocHom A W X (N.tensor Y Z) := by
  apply fourfold_hom_ext
  intro a b c d e x p i j k w u v s
  simp only [component_comp, tensorHom_pure, component_id, assocHom_pure, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  conv_lhs => rw [left_reorder]
  conv_rhs => rw [right_reorder]
  apply Finset.sum_congr rfl
  rintro ⟨z,l,m,t,n⟩ _
  let vector := N.pure W _ a t e n w (N.pure X _ b z t m u (N.pure Y Z c d z l v s))
  simpa only [Finset.sum_smul, ← mul_assoc, vector] using
    congrArg (· • vector) (A.pentagon a b c d e x p z t i j k l m n)

end CatLib.FusionMultiplicity.Rules
