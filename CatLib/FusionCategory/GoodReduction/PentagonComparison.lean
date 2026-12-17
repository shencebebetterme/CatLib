/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:37:38 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonDifferential

/-! # Comparison of the third differentials in scalar and categorical coordinates -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.DavydovYetter
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.FusionChannels CatLib.FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M}
local notation "L" => GradedVec.line k

private theorem sum_pairs {X Y E : Type} [Fintype X] [Fintype Y] [AddCommMonoid E] (f : X → Y → E) :
    (∑ x, ∑ y, f x y) = ∑ z : X × Y, f z.1 z.2 := by
  rw [Fintype.sum_prod_type]

omit [DecidableEq I] [DecidableEq M] in
private theorem by_four_output {E : Type} [AddCommMonoid E]
    (f : Path I M → Path I M → Path I M → E) (p : I → M → M → I → M → E)
    (g : Path I M → Path I M → E)
    (h : ∀ (s : I) (l m : M) (t : I) (n : M),
      (∑ q, ∑ v, f q (t,v,n) (s,l,m)) = p s l m t n + ∑ r, g (s,l,r) (t,m,n)) :
    (∑ q, ∑ r, ∑ u, f q r u) =
    (∑ s, ∑ l, ∑ m, ∑ t, ∑ n, p s l m t n) + ∑ q, ∑ r, g q r := by
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (I × M × M × I × M))) rfl
    fun v _ => h v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  rw [Finset.sum_add_distrib] at eq
  simp only [sum_pairs] at eq ⊢
  refine Eq.trans ?_ (eq.trans (congrArg₂ (· + ·) rfl ?_))
  · refine Fintype.sum_equiv
      ⟨fun ⟨q,⟨t,v,n⟩,s,l,m⟩ => ((s,l,m,t,n),q,v),
        fun ⟨⟨s,l,m,t,n⟩,q,v⟩ => (q,(t,v,n),s,l,m),fun _ => rfl,fun _ => rfl⟩ _ _ ?_
    rintro ⟨q,⟨t,v,n⟩,s,l,m⟩
    rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨⟨s,l,m,t,n⟩,r⟩ => ((s,l,r),t,m,n),
        fun ⟨⟨s,l,r⟩,t,m,n⟩ => ((s,l,m,t,n),r),fun _ => rfl,fun _ => rfl⟩ _ _ ?_
    rintro ⟨⟨s,l,m,t,n⟩,r⟩
    rfl

set_option maxHeartbeats 1100000 in
/-- The third differential acts on coefficients by the five scalar faces. -/
theorem categorical_differential (A : N.Recoupling k) (B : AssociatorCochain A.Space) :
    d₃ A.Space k B = family A (differential A.F (entries A B)) := by
  funext W X Y Z
  simp only [d₃,LinearMap.coe_mk,AddHom.coe_mk,sub_eq_iff_eq_add]
  change
    N.tensorHom (transformation A B W X Y) (𝟙 Z) ≫ Rules.assocHom A W (N.tensor X Y) Z ≫
        N.tensorHom (𝟙 W) (Rules.assocHom A X Y Z) +
    N.tensorHom (Rules.assocHom A W X Y) (𝟙 Z) ≫ transformation A B W (N.tensor X Y) Z ≫
        N.tensorHom (𝟙 W) (Rules.assocHom A X Y Z) +
    N.tensorHom (Rules.assocHom A W X Y) (𝟙 Z) ≫ Rules.assocHom A W (N.tensor X Y) Z ≫
        N.tensorHom (𝟙 W) (transformation A B X Y Z) =
    homFour N (differential A.F (entries A B)) W X Y Z +
    (transformation A B (N.tensor W X) Y Z ≫ Rules.assocHom A W X (N.tensor Y Z) +
      Rules.assocHom A (N.tensor W X) Y Z ≫ transformation A B W X (N.tensor Y Z))
  have hs := supported_differential (show Admissible N A.F from A.supportF) (admissible_entries A B)
  apply Recoupling.fourfold_ext
  intro a b c d e x y i j r w u v z
  simp only [component_add_apply,component_comp,Rules.tensorHom_pure,Rules.assocHom_pure,
    transformation_pure,homFour_pure hs,map_sum,_root_.map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,Finset.smul_sum,smul_smul,← Finset.sum_add_distrib]
  apply by_four_output
  intro s l m t n
  simp only [differential,Pi.add_apply,Pi.sub_apply,sub_add_cancel,sub_smul,add_smul,
    long,short,Finset.sum_add_distrib,Finset.sum_smul,← mul_assoc]
  abel

set_option maxHeartbeats 900000 in
/-- Supported coefficients are determined by the action on graded spaces. -/
theorem family_injective (A : N.Recoupling k) {P Q : Quad I M k}
    (hP : Supported N P) (hQ : Supported N Q) (eq : family A P = family A Q) : P = Q := by
  funext a b c d e x y s t i j r l m n
  by_cases h : N.allows c d s l ∧ N.allows b s t m ∧ N.allows a t e n
  · let v := N.pure _ (L d) y d e r (N.leftPath a b c y (x,i,j)) (lineOne d)
    have he : homFour N P (L a) (L b) (L c) (L d) = homFour N Q (L a) (L b) (L c) (L d) :=
      congrFun (congrFun (congrFun (congrFun eq (L a)) (L b)) (L c)) (L d)
    have hv := congrArg (fun f => readFour N a b c d e s t l m n (component f e v)) he
    simpa [v,leftPath,homFour_pure hP,homFour_pure hQ,
      readFour_pure N a b c d e s t l m n h.1 h.2.1 h.2.2,mul_ite] using hv
  · have zero (R : Quad I M k) (hr : Supported N R) : R a b c d e x y s t i j r l m n = 0 := by
      by_contra hn
      exact h (hr a b c d e x y s t i j r l m n hn).2.2.2
    rw [zero _ hP,zero _ hQ]

end CatLib.FusionMultiplicity.PentagonCoordinates
