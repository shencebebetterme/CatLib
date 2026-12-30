/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:20:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RootAction

/-! # The coordinate ring of the ordered cover

The coefficients map into the polynomial ring in the roots. Evaluating
at a generic tuple proves that these roots in the normalization are
algebraically independent. We can therefore lift an ordered point with
any prescribed labeling.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {k L : Type} [Field k] [Field L]

def coefficientMap (w : Fin n → I) (k : Type) [Field k] : Base w k →+* Ordered n k :=
  (aeval (encode w X)).toRingHom

theorem coefficient_X (i : Coord w) :
    coefficientMap w k (X i) = encode w X i := aeval_X _ _

theorem coefficient_C (a : k) : coefficientMap w k (C a) = C a := aeval_C _ _

namespace RootFrame

variable {P : NormalExtension (Base w k)} (Y : RootFrame P)

def ordered : Ordered n k →+* P.S :=
  eval₂Hom ((algebraMap (Base w k) P.S).comp C) Y.root

theorem ordered_X (i : Fin n) : Y.ordered (X i) = Y.root i := eval₂Hom_X' _ _ _

theorem ordered_C (a : k) :
    Y.ordered (C a) = algebraMap (Base w k) P.S (C a) := eval₂Hom_C _ _ _

theorem over_base : Y.ordered.comp (coefficientMap w k) = algebraMap (Base w k) P.S := by
  apply ringHom_ext
  · intro a
    rw [RingHom.comp_apply,coefficient_C,Y.ordered_C]
  intro i
  rw [RingHom.comp_apply,coefficient_X]
  have e := encode_map w X Y.ordered
  rw [show Y.ordered ∘ X = Y.root from funext Y.ordered_X,Y.coefficients] at e
  exact (congrFun e i).symm

theorem independent : Function.Injective Y.ordered := by
  let O := Ordered n k
  let F := FractionRing O
  let L := AlgebraicClosure F
  let u := (algebraMap F L).comp (algebraMap O F)
  have inj : Function.Injective u := (algebraMap F L).injective.comp (IsFractionRing.injective O F)
  obtain ⟨y,hy⟩ := P.extend_point (u.comp (coefficientMap w k))
  have e : encode w (y ∘ Y.root) = encode w (u ∘ X) := by
    rw [Y.encode_at,encode_map]
    funext i
    exact (hy (X i)).trans (congrArg u (coefficient_X _))
  obtain ⟨σ,_,h⟩ := (orbit w (inj.comp X_injective)).mp e
  have eq : y.comp Y.ordered = u.comp (rename σ.symm).toRingHom := by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply,Y.ordered_C,hy,RingHom.comp_apply,coefficient_C]
      change u (C a) = u (rename σ.symm (C a))
      rw [rename_C]
    intro i
    change y (Y.ordered (X i)) = u (rename σ.symm (X i))
    rw [rename_X,Y.ordered_X]
    have c := congrFun h (σ.symm i)
    simpa using c
  have r : Function.Injective (y.comp Y.ordered) := by
    rw [eq]
    exact inj.comp (rename_injective _ σ.symm.injective)
  exact fun _ _ e => r (congrArg y e)

theorem extend [IsAlgClosed L] (f : Ordered n k →+* L) :
    ∃ u : P.S →+* L, ∀ a, u (Y.ordered a) = f a := by
  let := (coefficientMap w k).toAlgebra
  let := Y.ordered.toAlgebra
  let : IsScalarTower (Base w k) (Ordered n k) P.S :=
    IsScalarTower.of_algebraMap_eq' Y.over_base.symm
  let : Algebra.IsIntegral (Ordered n k) P.S := Algebra.IsIntegral.tower_top (Base w k)
  exact extend_to_integral (R := Ordered n k) (S := P.S) Y.independent f

theorem lift_tuple [IsAlgClosed L] (u : k →+* L) (z : Fin n → L) :
    ∃ y : P.S →+* L, y ∘ Y.root = z ∧
      y.comp (algebraMap (Base w k) P.S) = eval₂Hom u (encode w z) := by
  obtain ⟨y,hy⟩ := Y.extend (eval₂Hom u z)
  have e : y ∘ Y.root = z := by
    funext i
    rw [Function.comp_apply,← Y.ordered_X,hy,eval₂Hom_X']
  refine ⟨y,e,ringHom_ext ?_ ?_⟩
  · intro a
    rw [RingHom.comp_apply,← Y.ordered_C,hy,eval₂Hom_C,eval₂Hom_C]
  intro i
  rw [eval₂Hom_X',← e]
  exact (congrFun (Y.encode_at y) i).symm

theorem perm_surjective (σ : Equiv.Perm (Fin n)) (s : w ∘ σ = w) :
    ∃ g : P.G, Y.perm g = σ := by
  let O := Ordered n k
  let F := FractionRing O
  let L := AlgebraicClosure F
  let u := (algebraMap F L).comp (algebraMap O F)
  let z : Fin n → L := u ∘ X
  have inj : Function.Injective z :=
    (algebraMap F L).injective.comp ((IsFractionRing.injective O F).comp X_injective)
  obtain ⟨x,hx,ex⟩ := Y.lift_tuple (u.comp C) z
  obtain ⟨y,hy,ey⟩ := Y.lift_tuple (u.comp C) (z ∘ σ)
  rw [permute w _ σ s,← ex] at ey
  obtain ⟨g,hg⟩ := P.transitive y x (DFunLike.congr_fun ey)
  refine ⟨g,Equiv.ext fun i => inj ?_⟩
  rw [← hx,Function.comp_apply,Y.act,hg]
  exact (congrFun hy i).trans (congrFun hx _).symm

theorem perm_range : (Y.perm.range : Set (Equiv.Perm (Fin n))) =
    {σ : Equiv.Perm (Fin n) | w ∘ σ = w} := by
  ext σ
  constructor
  · rintro ⟨g,rfl⟩
    exact Y.colors g
  exact Y.perm_surjective σ

theorem ordered_equivariant (g : P.G) (a : Ordered n k) :
    g • Y.ordered a = Y.ordered (rename (Y.perm g) a) := by
  suffices e : (MulSemiringAction.toRingHom P.G P.S g).comp Y.ordered =
      Y.ordered.comp (rename (Y.perm g)).toRingHom from DFunLike.congr_fun e a
  apply ringHom_ext
  · intro b
    change g • Y.ordered (C b) = Y.ordered (rename _ (C b))
    rw [rename_C,Y.ordered_C,P.base]
  intro i
  change g • Y.ordered (X i) = Y.ordered (rename _ (X i))
  rw [rename_X,Y.ordered_X,Y.ordered_X,Y.act]

theorem ker_iff (g : P.G) :
    g ∈ Y.perm.ker ↔ ∀ a, g • Y.ordered a = Y.ordered a := by
  constructor
  · intro h a
    rw [Y.ordered_equivariant,show Y.perm g = 1 from h]
    exact congrArg Y.ordered (show rename _ a = a from DFunLike.congr_fun rename_id a)
  intro h
  apply MonoidHom.mem_ker.mpr
  refine Equiv.ext fun i => Y.injective ?_
  rw [Y.act,← Y.ordered_X,h,Y.ordered_X]
  rfl

end RootFrame
end CatLib.Frobenius.External.Companion.ColoredCoordinates
