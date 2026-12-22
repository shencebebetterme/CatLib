/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:58:44 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Action

/-! # Dimension scaling by the Jones index under tensoring with the basic bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]
variable (P : Inclusion N M)

namespace Frame
variable {X Z : ModuleCat.{0} N} {I : Type} [Fintype I]
  {Y : I → ModuleCat.{0} N}

theorem resolution (D : Frame X) (E : ∀ i, Frame (Y i))
    (p : ∀ i, X ⟶ Y i) (q : ∀ i, Y i ⟶ X) (h : ∑ i, p i ≫ q i = 𝟙 X) :
    trace P D (𝟙 X) = ∑ i, trace P (E i) (q i ≫ p i) := by
  rw [← h,trace_sum]
  exact Finset.sum_congr rfl fun _ _ => cyclic _ _ _ _ _

theorem sum_dim (D : Frame X) (E : ∀ i, Frame (Y i))
    (p : ∀ i, X ⟶ Y i) (q : ∀ i, Y i ⟶ X) (h : ∑ i, p i ≫ q i = 𝟙 X)
    (s : ∀ i, q i ≫ p i = 𝟙 (Y i)) :
    dim P D = ∑ i, dim P (E i) := by
  simp only [dim,resolution P D E p q h,s,Complex.re_sum]

end Frame

namespace Basis
variable {P} (B : Basis P) {X : ModuleCat.{0} N}

theorem scaling (D : Frame X) (E : Frame (P.action.obj X)) :
    Frame.dim P E = B.index * Frame.dim P D := by
  let e := B.coefficientIso
  let p (i : Fin D.size) := P.action.map (D.p i) ≫ e.inv
  let q (i : Fin D.size) := e.hom ≫ P.action.map (D.q i)
  have : P.action.Additive := { map_add := rfl }
  have h : ∑ i, p i ≫ q i = 𝟙 _ := by
    simp only [p,q,Category.assoc,Iso.inv_hom_id_assoc,← Functor.map_comp]
    rw [← Functor.map_sum,D.total,P.action.map_id]
  have s (i : Fin D.size) : q i ≫ p i = P.rightMul ((D.q i ≫ D.p i).hom 1) := by
    dsimp only [p,q]
    rw [Category.assoc,← Category.assoc (P.action.map _),← Functor.map_comp]
    have u := P.coefficient_comm ((D.q i ≫ D.p i).hom 1)
    have v (f : regular N ⟶ regular N) : (regularEnd N (.op (f.hom 1))).asHom = f :=
      (elementEquiv _).apply_symm_apply f
    rw [v] at u
    exact (cancel_mono e.hom).mp (by simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]; exact u.symm)
  unfold Frame.dim
  rw [Frame.resolution P E (fun _ => B.frame) p q h]
  simp_rw [s,B.trace]
  simp only [← Finset.mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Frame.trace,
    Frame.value,Category.id_comp]

end Basis

end CatLib.Subfactor
