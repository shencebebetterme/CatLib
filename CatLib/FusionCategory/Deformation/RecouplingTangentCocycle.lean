/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:52:55 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator
public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import CatLib.AlgebraicGeometry.DualPoints

/-! # The tangent of an actual recoupling

A solution `D` of the recoupling equations over `k[ε]/(ε²)` specializes to `A`.
Taking the second component of its forward entries defines an honest natural
three-cochain on `A.Space`. The scalar pentagon differentiates to the
categorical cocycle law, including for repeated fusion channels.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace CatLib.DavydovYetter.AssociatorCochain

/-- Build a three-cochain from joint naturality, without any additive assumptions. -/
def ofJointNatural {C : Type*} [Category* C] [MonoidalCategory C]
    (r : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
    (h : ∀ {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (p : Z ⟶ Z'),
      ((f ⊗ₘ g) ⊗ₘ p) ≫ r X' Y' Z' = r X Y Z ≫ (f ⊗ₘ (g ⊗ₘ p))) :
    AssociatorCochain C where
  app X := {
    app Y := {
      app Z := r X Y Z
      naturality := by
        intro Z Z' f
        simpa using h (𝟙 X) (𝟙 Y) f }
    naturality := by
      intro Y Y' g
      ext Z
      simpa using h (𝟙 X) g (𝟙 Z) }
  naturality := by
    intro X X' f
    ext Y Z
    simpa using h f (𝟙 Y) (𝟙 Z)

end CatLib.DavydovYetter.AssociatorCochain

namespace CatLib.FusionMultiplicity.Rules
open FusionChannels CatLib.Affine CatLib.DavydovYetter

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M}

namespace Recoupling
variable (A : N.Recoupling k) (D : N.Recoupling (DualNumber k))

/-- The residue of each forward matrix entry is the corresponding coefficient of `A`. -/
theorem fst_F (hD : D.map (residueDual k).toRingHom = A) (a b c d : I) (p q : Path I M) :
    (D.F a b c d p q).fst = A.F a b c d p q := by
  subst A
  rfl

/-- The product rule in dual numbers, ordered by position of the infinitesimal entry. -/
theorem snd_mul (x y : DualNumber k) : (x * y).snd = x.snd * y.fst + x.fst * y.snd := by
  simp [TrivSqZeroExt.snd_mul, add_comm, mul_comm]

/-- The linearized pentagon on channel labels at the point `A`. -/
theorem tangent_pentagon (hD : D.map (residueDual k).toRingHom = A)
    (a b c d e x p z t : I) (i j r l m n : M) :
    (∑ q : Path I M, ∑ v : M,
      ((D.F a b c p (x,i,j) q).snd * A.F a q.1 d e (p,q.2.2,r) (t,v,n) *
          A.F b c d t (q.1,q.2.1,v) (z,l,m) +
        A.F a b c p (x,i,j) q * (D.F a q.1 d e (p,q.2.2,r) (t,v,n)).snd *
          A.F b c d t (q.1,q.2.1,v) (z,l,m) +
        A.F a b c p (x,i,j) q * A.F a q.1 d e (p,q.2.2,r) (t,v,n) *
          (D.F b c d t (q.1,q.2.1,v) (z,l,m)).snd)) =
      ∑ g : M, ((D.F x c d e (p,j,r) (z,l,g)).snd * A.F a b z e (x,i,g) (t,m,n) +
        A.F x c d e (p,j,r) (z,l,g) * (D.F a b z e (x,i,g) (t,m,n)).snd) := by
  have he := congrArg TrivSqZeroExt.snd (D.pentagon a b c d e x p z t i j r l m n)
  simpa only [TrivSqZeroExt.snd_sum, snd_mul, TrivSqZeroExt.fst_mul, add_mul, A.fst_F D hD] using he

/-- The derivative of the forward recoupling as a linear map on arbitrary graded spaces. -/
def tangentHom (X Y Z : GradedVec k I) :
    N.tensor (N.tensor X Y) Z ⟶ N.tensor X (N.tensor Y Z) :=
  hom fun d => N.desc _ Z d fun x c j => N.desc X Y x fun a b i =>
    ∑ q, (D.F a b c d (x,i,j) q).snd • N.rightTree X Y Z a b c d q

theorem tangentHom_pure (X Y Z : GradedVec k I) (a b c d t : I) (i j : M)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c) :
    component (D.tangentHom X Y Z) d (N.pure _ Z t c d j (N.pure X Y a b t i x y) z) =
      ∑ q : Path I M, (D.F a b c d (t,i,j) q).snd •
        N.pure X _ a q.1 d q.2.2 x (N.pure Y Z b c q.1 q.2.1 y z) := by
  by_cases h : N.allows a b t i ∧ N.allows t c d j
  · simp [tangentHom, h.1, h.2, LinearMap.sum_apply, rightTree]
  · have zero (q : Path I M) : D.F a b c d (t,i,j) q = 0 := by
      by_contra hn
      exact h (by simpa [leftValid] using (D.supportF a b c d _ q hn).1)
    rcases not_and_or.mp h with h | h <;> simp [pure, *]

theorem tangentHom_natural {X Y Z X' Y' Z' : GradedVec k I}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    N.tensorHom (N.tensorHom f g) h ≫ D.tangentHom X' Y' Z' =
      D.tangentHom X Y Z ≫ N.tensorHom f (N.tensorHom g h) := by
  apply N.leftTriple_hom_ext
  intro a b c d e i j x y z
  simp [tangentHom_pure]

/-- The conventional three-cochain given by the derivative in all channels. -/
def tangentCochain : AssociatorCochain A.Space :=
  AssociatorCochain.ofJointNatural (C := A.Space) D.tangentHom D.tangentHom_natural

omit [DecidableEq I] [DecidableEq M] in
/-- Comparison by the common output tree, without assuming independence of its vectors. -/
theorem sum_by_output {E : Type*} [AddCommMonoid E]
    (f : Path I M → Path I M → Path I M → E) (g : Path I M → Path I M → E)
    (h : ∀ (z : I) (l m : M) (t : I) (n : M),
      (∑ q, ∑ v, f q (t,v,n) (z,l,m)) = ∑ r, g (z,l,r) (t,m,n)) :
    (∑ q, ∑ r, ∑ s, f q r s) = ∑ q, ∑ r, g q r := by
  let O := I × M × M × I × M
  let L : (O × Path I M × M) ≃ (Path I M × Path I M × Path I M) :=
    ⟨fun ⟨⟨z,l,m,t,n⟩,q,v⟩ => (q,(t,v,n),(z,l,m)),
     fun ⟨q,⟨t,v,n⟩,z,l,m⟩ => ((z,l,m,t,n),q,v), fun _ => rfl, fun _ => rfl⟩
  let R : (O × M) ≃ (Path I M × Path I M) :=
    ⟨fun ⟨⟨z,l,m,t,n⟩,r⟩ => ((z,l,r),(t,m,n)),
     fun ⟨⟨z,l,r⟩,t,m,n⟩ => ((z,l,m,t,n),r), fun _ => rfl, fun _ => rfl⟩
  have hl := L.sum_comp (fun p => f p.1 p.2.1 p.2.2)
  have hr := R.sum_comp (fun p => g p.1 p.2)
  have he : (∑ o : O, ∑ q, ∑ v, f q (o.2.2.2.1,v,o.2.2.2.2) (o.1,o.2.1,o.2.2.1)) =
      ∑ o : O, ∑ r, g (o.1,o.2.1,r) (o.2.2.2.1,o.2.2.1,o.2.2.2.2) :=
    Finset.sum_congr rfl fun ⟨z,l,m,t,n⟩ _ => h z l m t n
  simp only [Fintype.sum_prod_type, L, R, Equiv.coe_fn_mk] at hl hr he ⊢
  exact hl.symm.trans (he.trans hr)

/-- Equality on left-associated quadruples of pure inputs suffices. -/
theorem fourfold_ext (W X Y Z : GradedVec k I) {V : GradedVec k I}
    {f g : N.tensor (N.tensor (N.tensor W X) Y) Z ⟶ V}
    (h : ∀ a b c d e x y i j r (w : Fiber W a) (u : Fiber X b) (v : Fiber Y c) (s : Fiber Z d),
      component f e (N.pure _ Z y d e r (N.pure _ Y x c y j (N.pure W X a b x i w u) v) s) =
      component g e (N.pure _ Z y d e r (N.pure _ Y x c y j (N.pure W X a b x i w u) v) s)) : f = g := by
  apply N.leftTriple_hom_ext
  intro x c d e y j r wu v s
  let ins := ((N.pure _ Z y d e r).flip s).comp ((N.pure (N.tensor W X) Y x c y j).flip v)
  have he : (component f e).comp ins = (component g e).comp ins :=
    N.tensor_ext W X x fun a b i _ w u => h a b c d e x y i j r w u v s
  exact DFunLike.congr_fun he wu

set_option maxHeartbeats 1500000 in
/-- The scalar derivative evaluated on pure tensors gives the linearized categorical pentagon. -/
theorem tangentHom_pentagon (hD : D.map (residueDual k).toRingHom = A) (W X Y Z : GradedVec k I) :
    N.tensorHom (D.tangentHom W X Y) (𝟙 Z) ≫ assocHom A W (N.tensor X Y) Z ≫
        N.tensorHom (𝟙 W) (assocHom A X Y Z) +
    N.tensorHom (assocHom A W X Y) (𝟙 Z) ≫ D.tangentHom W (N.tensor X Y) Z ≫
        N.tensorHom (𝟙 W) (assocHom A X Y Z) +
    N.tensorHom (assocHom A W X Y) (𝟙 Z) ≫ assocHom A W (N.tensor X Y) Z ≫
        N.tensorHom (𝟙 W) (D.tangentHom X Y Z) =
    D.tangentHom (N.tensor W X) Y Z ≫ assocHom A W X (N.tensor Y Z) +
      assocHom A (N.tensor W X) Y Z ≫ D.tangentHom W X (N.tensor Y Z) := by
  apply fourfold_ext
  intro a b c d e x p i j r w u v s
  simp only [component_add_apply, component_comp, tensorHom_pure, component_id, assocHom_pure,
    tangentHom_pure, map_sum, _root_.map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
  apply sum_by_output
  intro z l m t n
  let vector := N.pure W _ a t e n w (N.pure X _ b z t m u (N.pure Y Z c d z l v s))
  simpa only [Finset.sum_smul, ← mul_assoc, add_smul, vector] using
    congrArg (· • vector) (A.tangent_pentagon D hD a b c d e x p z t i j r l m n)

theorem tangentCochain_closed (hD : D.map (residueDual k).toRingHom = A) :
    d₃ A.Space k (A.tangentCochain D) = 0 := by
  funext W X Y Z
  simp only [d₃, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero]
  exact A.tangentHom_pentagon D hD W X Y Z

/-- A tangent point of the matrix scheme gives a natural associator on
`FirstOrder A.Space`, with the full pentagon and invertible components. -/
def firstOrderAssociator (hD : D.map (residueDual k).toRingHom = A) :
    AssociatorDeformation A.Space :=
  AssociatorDeformation.deform k ⟨A.tangentCochain D, A.tangentCochain_closed D hD⟩

@[simp] theorem firstOrderAssociator_variation (hD : D.map (residueDual k).toRingHom = A) :
    (A.firstOrderAssociator D hD).variation = A.tangentCochain D := rfl

end Recoupling
end CatLib.FusionMultiplicity.Rules
