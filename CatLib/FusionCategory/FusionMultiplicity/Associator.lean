/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Tensor

/-! # Associators with fusion multiplicities

A path consists of an intermediate simple, an inner multiplicity index
and an outer multiplicity index. Forward and inverse recouplings may
have different coefficients in a non-orthogonal basis.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CatLib
open CatLib.FusionChannels
namespace CatLib.FusionMultiplicity

abbrev Path (I : Type z) (M : Type) := I × M × M

namespace Rules
variable {I : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] (N : Rules I M)

def leftValid (a b c d : I) (p : Path I M) : Bool :=
  N.allows a b p.1 p.2.1 && N.allows p.1 c d p.2.2

def rightValid (a b c d : I) (p : Path I M) : Bool :=
  N.allows b c p.1 p.2.1 && N.allows a p.1 d p.2.2

/-- Forward and inverse associator matrices satisfying polynomial identities.
The equations make sense over a commutative ring before passage to a field. -/
structure Recoupling (k : Type z) [CommRing k] where
  F : I → I → I → I → Path I M → Path I M → k
  G : I → I → I → I → Path I M → Path I M → k
  supportF (a b c d : I) (x y : Path I M) : F a b c d x y ≠ 0 → N.leftValid a b c d x ∧ N.rightValid a b c d y
  supportG (a b c d : I) (x y : Path I M) : G a b c d x y ≠ 0 → N.leftValid a b c d x ∧ N.rightValid a b c d y
  rows (a b c d : I) (x y : Path I M) : ∑ z, F a b c d x z * G a b c d y z =
    if x = y ∧ N.leftValid a b c d x then 1 else 0
  columns (a b c d : I) (x y : Path I M) : ∑ z, G a b c d z x * F a b c d z y =
    if x = y ∧ N.rightValid a b c d x then 1 else 0
  triangle (a b d : I) (i : M) (hi : N.allows a b d i) (q : Path I M) :
    F a N.unit b d (a,N.unitSlot,i) q = if q = (b,N.unitSlot,i) then 1 else 0
  pentagon (a b c d e x p z t : I) (i j k l m n : M) :
    (∑ q : Path I M, ∑ v : M, F a b c p (x,i,j) q * F a q.1 d e (p,q.2.2,k) (t,v,n) *
      F b c d t (q.1,q.2.1,v) (z,l,m)) = ∑ g : M, F x c d e (p,j,k) (z,l,g) * F a b z e (x,i,g) (t,m,n)

variable {k : Type z} [Field k]

def rightTree (X Y Z : GradedVec k I) (a b c d : I) (q : Path I M) :
    Fiber X a →ₗ[k] Fiber Y b →ₗ[k] Fiber Z c →ₗ[k] Fiber (N.tensor X (N.tensor Y Z)) d :=
  LinearMap.mk₂ k (fun x y => (N.pure X _ a q.1 d q.2.2 x).comp (N.pure Y Z b c q.1 q.2.1 y))
    (by intros; ext; simp) (by intros; ext; simp)
    (by intros; ext; simp) (by intros; ext; simp)

def leftTree (X Y Z : GradedVec k I) (a b c d : I) (q : Path I M) :
    Fiber X a →ₗ[k] Fiber Y b →ₗ[k] Fiber Z c →ₗ[k] Fiber (N.tensor (N.tensor X Y) Z) d :=
  (N.pure X Y a b q.1 q.2.1).compr₂ (N.pure _ Z q.1 c d q.2.2)

variable {N} (A : N.Recoupling k)

def assocHom (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ⟶ N.tensor X (N.tensor Y Z) :=
  hom fun d => N.desc _ Z d fun x c j => N.desc X Y x fun a b i =>
    ∑ q, A.F a b c d (x,i,j) q • N.rightTree X Y Z a b c d q

def assocInv (X Y Z : GradedVec k I) : N.tensor X (N.tensor Y Z) ⟶ N.tensor (N.tensor X Y) Z :=
  hom fun d => N.desc X _ d fun a y j =>
    { toFun := fun u => N.desc Y Z y fun b c i =>
        (∑ q, A.G a b c d q (y,i,j) • N.leftTree X Y Z a b c d q) u
      map_add' u v := by apply N.tensor_ext; intro b c i hi w z; simp [hi, Finset.sum_add_distrib]
      map_smul' r u := by apply N.tensor_ext; intro b c i hi w z; simp [hi] }

theorem assocHom_pure (X Y Z : GradedVec k I) (a b c d t : I) (i j : M)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c) :
    component (assocHom A X Y Z) d (N.pure _ Z t c d j (N.pure X Y a b t i x y) z) =
      ∑ q : Path I M, A.F a b c d (t,i,j) q • N.pure X _ a q.1 d q.2.2 x (N.pure Y Z b c q.1 q.2.1 y z) := by
  by_cases h : N.allows a b t i ∧ N.allows t c d j
  · simp [assocHom, h.1, h.2, LinearMap.sum_apply, rightTree]
  · have zero (q : Path I M) : A.F a b c d (t,i,j) q = 0 := by
      by_contra hn
      exact h (by simpa [leftValid] using (A.supportF a b c d _ q hn).1)
    rcases not_and_or.mp h with h | h <;> simp [pure, *]

theorem assocInv_pure (X Y Z : GradedVec k I) (a b c d t : I) (i j : M)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c) :
    component (assocInv A X Y Z) d (N.pure X _ a t d j x (N.pure Y Z b c t i y z)) =
      ∑ q : Path I M, A.G a b c d q (t,i,j) • N.pure _ Z q.1 c d q.2.2 (N.pure X Y a b q.1 q.2.1 x y) z := by
  by_cases h : N.allows b c t i ∧ N.allows a t d j
  · simp [assocInv, h.1, h.2, LinearMap.sum_apply, leftTree, LinearMap.compr₂_apply]
  · have zero (q : Path I M) : A.G a b c d q (t,i,j) = 0 := by
      by_contra hn
      exact h (by simpa [rightValid] using (A.supportG a b c d q _ hn).2)
    rcases not_and_or.mp h with h | h <;> simp [pure, *]
end Rules
end CatLib.FusionMultiplicity
