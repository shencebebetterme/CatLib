/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:28:53 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Associator

/-! # Scalar obstruction formulas for recouplings with multiplicities

The four inputs of the pentagon are first fused from the left, then from
the right. A fivefold path likewise has three intermediate labels on each
side. The six summands of the fourth differential are indexed by precisely
the internal channels not already fixed by its source and target.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.PentagonCoordinates

variable {I M R : Type} [Fintype I] [Fintype M] [CommRing R]

/-- Coefficients of a forward associator prior to imposing any relations. -/
abbrev Triple (I M R : Type) := I → I → I → I → Path I M → Path I M → R

/-- Coefficients for a map from left to right association on four factors.
The first nine arguments are external labels, left intermediates and
right intermediates. The last six are the corresponding vertex indices. -/
abbrev Quad (I M R : Type) := I → I → I → I → I → I → I → I → I → M → M → M → M → M → M → R

/-- The long path minus the short path. -/
def defect (F : Triple I M R) : Quad I M R := fun a b c d e x y s t i j r l m n =>
  (∑ q : Path I M, ∑ v : M, F a b c y (x,i,j) q * F a q.1 d e (y,q.2.2,r) (t,v,n) *
    F b c d t (q.1,q.2.1,v) (s,l,m)) -
    ∑ g : M, F x c d e (y,j,r) (s,l,g) * F a b s e (x,i,g) (t,m,n)

/-- The six-term compatibility equation on five input labels, output label
`f`, intermediate labels `x y z` and `s t u`, and the eight vertex indices. -/
def Closed {E : Type} [AddCommGroup E] [Module R E]
    (F : Triple I M R) (P : Quad I M E) : Prop :=
  ∀ (a b c d e f x y z s t u : I) (i j r l m n o p : M),
  (∑ g : M,
      (F y d e f (z,r,l) (s,m,g)) • P a b c s f x y t u i j g n o p) +
  (∑ v : I, ∑ α : M, ∑ β : M, ∑ γ : M,
      (F a b c y (x,i,j) (v,α,β) * F b c s u (v,α,γ) (t,n,o)) • P a v d e f y z s u β r l m γ p) +
  (∑ v : I, ∑ α : M, ∑ β : M, ∑ w : I, ∑ δ : M, ∑ ε : M, ∑ g : M,
      (F a b c y (x,i,j) (v,α,β) * F a v d z (y,β,r) (w,δ,ε) *
        F a w e f (z,ε,l) (u,g,p)) • P b c d e u v w s t α δ g m n o) =
  (∑ w : I, ∑ δ : M, ∑ ε : M, ∑ v : I, ∑ α : M, ∑ β : M, ∑ g : M,
      (F a v e f (z,β,l) (u,g,p) * F b w e u (v,α,g) (t,ε,o) *
        F c d e t (w,δ,ε) (s,m,n)) • P a b c d z x y w v i j r δ α β) +
  (∑ g : M,
      (F a b t f (x,i,g) (u,o,p)) • P x c d e f y z s t j r l m n g) +
  (∑ w : I, ∑ δ : M, ∑ ε : M, ∑ γ : M,
      (F x c d z (y,j,r) (w,δ,ε) * F c d e t (w,δ,γ) (s,m,n)) • P a b w e f x z t u i ε l γ o p)

/-- Collapse the independent vertex choices into one path index. -/
private theorem flatten {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → R) :
    (∑ x, ∑ y, f x y) = ∑ z : X × Y, f z.1 z.2 := by
  rw [Fintype.sum_prod_type]

private theorem cancel_paths {a b c d e f g h i j l m : R}
    (ha : a = d) (hb : b = j) (hc : c = f) (he : e = g) (hh : h = l) (hi : i = m) :
    a - b + (c - d) + (e - f) = g - h + (i - j) + (l - m) := by
  rw [ha,hb,hc,he,hh,hi]
  abel

set_option maxHeartbeats 1200000 in
/-- The pentagon defect satisfies the six-term identity over an arbitrary ring,
without assuming any of the recoupling equations. The six permutations match
the boundary paths, including the three naturality squares. -/
theorem closed_defect (F : Triple I M R) : Closed F (defect F) := by
  intro a b c d e f x y z s t u i j r l m n o p
  simp only [defect, smul_eq_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [flatten]
  apply cancel_paths
  · refine Fintype.sum_equiv
      ⟨fun ⟨g,⟨v,α,β⟩,γ⟩ => (v,α,β,γ,g),
       fun ⟨v,α,β,γ,g⟩ => (g,(v,α,β),γ), fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨g,⟨v,α,β⟩,γ⟩
    dsimp
    ac_rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨g,h⟩ => (h,g),
       fun ⟨h,g⟩ => (g,h), fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨g,h⟩
    dsimp
    ac_rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨v,α,β,γ,⟨w,δ,ε⟩,g⟩ => (v,α,β,w,δ,ε,g,γ),
       fun ⟨v,α,β,w,δ,ε,g,γ⟩ => (v,α,β,γ,(w,δ,ε),g), fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨v,α,β,γ,⟨w,δ,ε⟩,g⟩
    dsimp
    ac_rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨v,α,β,w,δ,ε,g,⟨ζ,η,θ⟩,κ⟩ => (ζ,η,κ,w,θ,ε,g,(v,α,β),δ),
       fun ⟨ζ,η,κ,w,θ,ε,g,⟨v,α,β⟩,δ⟩ => (v,α,β,w,δ,ε,g,(ζ,η,θ),κ), fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨v,α,β,w,δ,ε,g,⟨ζ,η,θ⟩,κ⟩
    dsimp
    ac_rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨w,δ,ε,v,α,β,g,h⟩ => (w,δ,h,ε,(v,α,β),g),
       fun ⟨w,δ,h,ε,⟨v,α,β⟩,g⟩ => (w,δ,ε,v,α,β,g,h), fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨w,δ,ε,v,α,β,g,h⟩
    dsimp
    ac_rfl
  · refine Fintype.sum_equiv
      ⟨fun ⟨g,⟨w,δ,ε⟩,γ⟩ => (w,δ,ε,γ,g),
       fun ⟨w,δ,ε,γ,g⟩ => (g,(w,δ,ε),γ), fun _ => rfl, fun _ => rfl⟩ _ _ ?_
    rintro ⟨g,⟨w,δ,ε⟩,γ⟩
    dsimp
    ac_rfl

end CatLib.FusionMultiplicity.PentagonCoordinates
