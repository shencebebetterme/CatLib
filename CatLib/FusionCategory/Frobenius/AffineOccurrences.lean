/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:27:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteFieldDegree

/-! # Recognizing a Frobenius class on the normalization

The residual action at a geometric point suffices. Its coordinates
then lie in the specified finite field. The criterion is independent
of the field model and compatible with conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension
open MvPolynomial

variable {k J A : Type} [Field k] [Finite k] [Group A]
  {P : NormalExtension (MvPolynomial J k)} {D : MvPolynomial J k} {π : P.G →* A}
  {t : ℕ} [Fact t.Prime] [CharP k t] {d : ℕ+} {g : P.G}

/-- The cardinality-power equation at a lift of some point of the open. -/
def Occurs (P : NormalExtension (MvPolynomial J k)) (D : MvPolynomial J k)
    (t : ℕ) [Fact t.Prime] [CharP k t] (d : ℕ+) (g : P.G) : Prop :=
  ∃ (L : Type) (_ : Field L) (i : Ext k t d →+* L) (y : P.S →+* L),
    y (algebraMap (MvPolynomial J k) P.S D) ≠ 0 ∧
    (∀ a : k, y (algebraMap (MvPolynomial J k) P.S (C a)) = i (algebraMap k (Ext k t d) a)) ∧
    ∀ s, y (g • s) = y s ^ Nat.card (Ext k t d)

theorem Occurs.conjugate (h : P.Occurs D t d g) (a : P.G) :
    P.Occurs D t d (a*g*a⁻¹) := by
  obtain ⟨L,f,i,y,nz,ka,e⟩ := h
  let u := y.comp (MulSemiringAction.toRingHom P.G P.S a⁻¹)
  have b (r) : u (algebraMap (MvPolynomial J k) P.S r) = y (algebraMap (MvPolynomial J k) P.S r) := congrArg y (P.base a⁻¹ r)
  refine ⟨L,f,i,u,by rw [b]; exact nz,fun x => (b _).trans (ka x),fun s => ?_⟩
  change y (a⁻¹ • ((a*g*a⁻¹) • s)) = y (a⁻¹ • s) ^ _
  rw [mul_smul,mul_smul,inv_smul_smul,e]

theorem occurs_at (P : NormalExtension (MvPolynomial J k)) (x : Point D t d) :
    P.Occurs D t d (P.atPoint (evalPoint x)).g := by
  let i := algebraMap (Ext k t d) (AlgebraicClosure (Ext k t d))
  let Y := P.atPoint (evalPoint x)
  refine ⟨_,inferInstance,i,Y.point,?_,fun a => ?_,Y.fr⟩
  · rw [Y.above]
    exact (map_ne_zero_iff _ i.injective).mpr x.property
  rw [Y.above]
  exact congrArg i (aeval_C x.val a)

theorem Occurs.point (h : P.Occurs D t d g) (u : P.Unramified D π) :
    ∃ x : Point D t d, IsConj (π g)⁻¹ ((u.classes t).frob d x) := by
  obtain ⟨L,f,i,y,nz,kc,e⟩ := h
  have root (r) : ∃ z, i z = y (algebraMap (MvPolynomial J k) P.S r) := by
    apply finite_range
    rw [← e,P.base]
  choose z hz using root
  let x : J → Ext k t d := fun j => z (X j)
  have eq : y.comp (algebraMap (MvPolynomial J k) P.S) =
      i.comp (aeval x).toRingHom := by
    apply ringHom_ext
    · intro a
      exact (kc a).trans (congrArg i (aeval_C x a).symm)
    intro j
    change y (algebraMap (MvPolynomial J k) P.S (X j)) = i (aeval x (X j : MvPolynomial J k))
    rw [aeval_X]
    exact (hz (X j)).symm
  have good : aeval x D ≠ 0 := by
    intro bad
    apply nz
    exact (DFunLike.congr_fun eq D).trans ((congrArg i bad).trans (map_zero _))
  refine ⟨⟨x,good⟩,u.class_at ⟨x,good⟩ i y (DFunLike.congr_fun eq) ?_⟩
  rw [← FiniteField.natCard_extension k t d.val]
  exact e

theorem Unramified.at_degree_iff (u : P.Unramified D π) (onto : Function.Surjective π)
    (t : ℕ) [Fact t.Prime] [CharP k t] (d : ℕ+) (x : A) :
    (∃ z : Point D t d, IsConj ((u.classes t).frob d z) x) ↔
      ∃ g, P.Occurs D t d g ∧ (π g)⁻¹ = x := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨a,rfl⟩ := isConj_iff.mp h
    obtain ⟨b,rfl⟩ := onto a
    refine ⟨_,(P.occurs_at z).conjugate b,?_⟩
    rw [map_mul,map_mul,map_inv,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
    rfl
  rintro ⟨g,h,rfl⟩
  obtain ⟨z,c⟩ := h.point u
  exact ⟨z,c.symm⟩

theorem Unramified.forward_iff [Finite J] (u : P.Unramified D π) (onto : Function.Surjective π)
    (b : ∃ n : ℕ+, Nonempty (Point D t n)) (x : A) :
    x ∈ ((u.classes t).tests b).forward ↔
      ∃ (d : ℕ+) (g : P.G), P.Occurs D t d g ∧ (π g)⁻¹ = x := by
  constructor
  · rintro ⟨d,pos,y,m,e⟩
    obtain ⟨z,rfl⟩ := ((u.classes t).mem pos).mp m
    exact ⟨⟨d,pos⟩,(u.at_degree_iff onto t _ _).mp ⟨z,e⟩⟩
  rintro ⟨d,g,h,rfl⟩
  obtain ⟨z,c⟩ := h.point u
  exact ⟨_,d.pos,_,(u.classes t).represents b z,c.symm⟩

end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
