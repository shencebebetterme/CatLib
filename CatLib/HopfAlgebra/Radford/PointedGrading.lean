/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:25:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.GradedProjection
public import CatLib.HopfAlgebra.GroupLikeEmbedding
public import CatLib.HopfAlgebra.PointedCoradical

/-! # The group algebra projection of a coradically graded pointed Hopf algebra

For any nonnegatively graded pointed Hopf algebra whose degree-zero
component is the coradical, the group algebra of its grouplikes admits
a canonical bialgebra retraction. This gives the Radford normal form
and its smash multiplication in EGNO 8.25.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra MonoidAlgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

section Factor
variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring K] [Bialgebra k K]
    (i : K →ₐc[k] A) (inj : Function.Injective i) (p : A →ₐc[k] A)
    (hmem : ∀ a, p a ∈ i.toAlgHom.range) (hfix : ∀ h, p (i h) = i h)

/-- The algebra map into the embedded range. -/
def factorAlg : A →ₐ[k] K :=
  (AlgEquiv.ofInjective i.toAlgHom inj).symm.toAlgHom.comp (p.toAlgHom.codRestrict i.toAlgHom.range hmem)

theorem inclusion_factorAlg (a : A) : i (factorAlg i inj p hmem a) = p a :=
  congrArg Subtype.val ((AlgEquiv.ofInjective i.toAlgHom inj).apply_symm_apply ⟨p a,hmem a⟩)

include hfix in
/-- A bialgebra projection factors through a given embedded bialgebra
when its image lies there and it fixes the embedding. -/
def factorBialg : A →ₐc[k] K := by
  let f := factorAlg i inj p hmem
  have left (x : K) : f (i x) = x := inj ((inclusion_factorAlg i inj p hmem _).trans (hfix x))
  have left₂ (t : K ⊗[k] K) : TensorProduct.map f.toLinearMap f.toLinearMap
      (TensorProduct.map i.toLinearMap i.toLinearMap t) = t := by
    induction t with
    | tmul x y => exact (congrArg₂ (TensorProduct.tmul k) (left x) (left y))
    | add x y hx hy => simp only [map_add,hx,hy]
  refine BialgHom.ofAlgHom f (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
  · change counit (R := k) (f a) = counit a
    exact (CoalgHomClass.counit_comp_apply i (f a)).symm.trans
      ((congrArg (counit (R := k)) (inclusion_factorAlg i inj p hmem a)).trans (CoalgHomClass.counit_comp_apply p a))
  · change TensorProduct.map f.toLinearMap f.toLinearMap (comul a) = comul (f a)
    apply (Function.LeftInverse.injective left₂)
    calc
      _ = TensorProduct.map p.toLinearMap p.toLinearMap (comul a) := by
        generalize comul (R := k) a = t
        induction t with
        | tmul x y =>
          exact congrArg₂ (TensorProduct.tmul k) (inclusion_factorAlg i inj p hmem x)
            (inclusion_factorAlg i inj p hmem y)
        | add x y hx hy => simp only [map_add,hx,hy]
      _ = comul (p a) := CoalgHomClass.map_comp_comul_apply p a
      _ = _ := (congrArg (comul (R := k)) (inclusion_factorAlg i inj p hmem a).symm).trans
        (CoalgHomClass.map_comp_comul_apply i (f a)).symm

theorem factorBialg_apply (a : A) : i (factorBialg i inj p hmem hfix a) = p a :=
  inclusion_factorAlg i inj p hmem a

theorem factorBialg_inclusion (h : K) : factorBialg i inj p hmem hfix (i h) = h :=
  inj ((factorBialg_apply i inj p hmem hfix _).trans (hfix h))

end Factor

section Pointed
variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
local notation "K" => MonoidAlgebra k (GroupLike k A)
local notation "i" => liftGroupLikeBialgHom (R := k) (A := A)

/-- The image of the grouplike bialgebra embedding is exactly their linear span. -/
theorem range_groupLikeAlgebra :
    (i).toLinearMap.range = Submodule.span k (Set.range fun g : GroupLike k A => g.val) := by
  let b := MonoidAlgebra.basis (GroupLike k A) k
  have eq : (fun g : GroupLike k A => i (b g)) = GroupLike.val := funext (liftGroupLikeBialgHom_basis k A)
  rw [← eq]
  change _ = Submodule.span k (Set.range ((i).toLinearMap ∘ b))
  rw [Set.range_comp]
  rw [← Submodule.map_span, b.span_eq, Submodule.map_top]

variable (d : ℕ → Submodule k A) [GradedAlgebra d]
    (hε : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ d n, counit (R := k) x = 0)
    (hΔ : ∀ n : ℕ, ∀ x ∈ d n, comul (R := k) x ∈ tensorDegree d n)
    (pt : IsPointedCoalgebra k A) (cor : d 0 = coalgebraCoradicalFiltration k A 0)

/-- The projection onto the group algebra in a coradically graded pointed Hopf algebra. -/
def pointedProjection : A →ₐc[k] K := by
  have hr : (i).toLinearMap.range = d 0 := range_groupLikeAlgebra.trans (cor.trans pt.coradical_zero_eq_span).symm
  apply factorBialg i (liftGroupLikeBialgHom_injective k A) (gradeZeroBialg d hε hΔ)
  · intro a
    change gradeZeroAlg d a ∈ (i).toLinearMap.range
    rw [hr]
    exact (DirectSum.decompose d a 0).property
  · intro h
    apply gradeZero_same
    rw [← hr]
    exact ⟨h,rfl⟩

theorem pointedProjection_inclusion (h : K) : pointedProjection d hε hΔ pt cor (i h) = h := by
  unfold pointedProjection
  apply factorBialg_inclusion

/-- Multiplication by the grouplike algebra identifies the coinvariants tensored
with it with the original graded algebra, without dimension restrictions. -/
def pointedNormalEquiv :
    (projection i (pointedProjection d hε hΔ pt cor)).range ⊗[k] K ≃ₗ[k] A :=
  normalEquiv i _ (pointedProjection_inclusion d hε hΔ pt cor)

end Pointed
end CatLib.RadfordBiproduct

