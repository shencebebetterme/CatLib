/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:26:37 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Regroup
public import CatLib.FusionCategory.Pointed.Marked.Product
public import CatLib.FusionCategory.Pointed.Marked.Subgroup
public import CatLib.Models.GradedVec.Twist.CentralLineProduct

/-! # Realizing the fiber product in the centralizer of the anti-diagonal -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
variable [CharZero k] {B : Type u} [CommGroup B] [Finite B]
open Witt
namespace Base
variable {S : Base k B} {X Y : S.Extension} {Z : Witt.Model k}
  (p : Witt.Product X.model Y.model Z)
  {T W : LagrangianExtension k B}

def leftLabel (T W : LagrangianExtension k B) (χ : B →* kˣ) : T.fiber W :=
  ⟨(T.mark χ,1),(T.mark_degree χ).trans W.p.map_one.symm⟩

theorem marked_contraction (T W : LagrangianExtension k B) :
    ∃ (R : LagrangianExtension k B) (f : T.fiber W →* R.E),
      Function.Surjective f ∧
      (∀ x, R.form.q (f x) = T.form.q x.val.1 * W.form.q x.val.2) ∧
      (∀ χ, f (leftLabel T W χ) = R.mark χ) ∧
      R.classOf = T.classOf * W.classOf := by
  obtain ⟨R,f,s,_,d,q,h⟩ := T.contraction W
  refine ⟨R,f,s,q,?_,h⟩
  intro χ
  have t : f (leftLabel T W χ) ∈ R.mark.range := by
    rw [R.mark_range,MonoidHom.mem_ker,d]
    exact T.mark_degree χ
  obtain ⟨ψ,a⟩ := t
  rw [← a]
  apply congrArg R.mark
  apply MonoidHom.ext
  intro z
  obtain ⟨v,rfl⟩ := R.surjective z
  obtain ⟨y,rfl⟩ := s v
  rw [← R.mark_value,a,d,← T.mark_value]
  let x := leftLabel T W χ
  have r : polarization R.form.q (f x) (f y) =
      polarization T.form.q x.val.1 y.val.1 * polarization W.form.q x.val.2 y.val.2 := by
    simp only [polarization,← map_mul,q,Subgroup.coe_mul,Prod.fst_mul,Prod.snd_mul]
    rw [div_mul_div_comm,mul_mul_mul_comm (T.form.q x.val.1) (W.form.q x.val.2)]
  exact r.trans (by simp [x,leftLabel,polarization,W.form.q_one])

omit [IsAlgClosed k] [CharZero k] in
theorem pair_left {M N : Witt.Model k} (r : Witt.Product M N Z) (x : (Skeleton M.C)ˣ) :
    r.pairMap (x,1) = Units.map (Skeleton.monoidHom r.F) x :=
  (congrArg (Units.map (Skeleton.monoidHom r.F) x * ·)
    (Units.map (Skeleton.monoidHom r.G)).map_one).trans (mul_one _)

theorem fiber_embedding (a : Presents X T) (b : Presents Y W)
    (L : LinearBraidedEmbedding k S.P.carrier Z.C)
    (l : ∀ χ, Units.map (Skeleton.monoidHom L.F) (S.label χ) = antiMap p χ) :
    ∃ (D : PointedBraidedFusion k) (u : T.fiber W ≃* D.U)
      (j : LinearBraidedEmbedding k D.carrier Z.C),
      (∀ x, scalar D (u x) = T.form.q x.val.1 * W.form.q x.val.2) ∧
      (∀ χ, Units.map (Skeleton.monoidHom j.F) (u (leftLabel T W χ)) =
        p.pairMap (X.chars χ,1)) ∧
      ∀ V U, Centralizes (L.F.obj V) (j.F.obj U) := by
  obtain ⟨pt,e,q,r⟩ := pair_labels p a b
  let K : T.fiber W →* (pointed Z pt).U := e.toMonoidHom.comp (T.fiber W).subtype
  obtain ⟨D,u,j,t⟩ := subgroup_embedding (C := pointed Z pt) K
    (e.injective.comp Subtype.val_injective)
  refine ⟨D,u,j,fun x => (mark_scalar j _).symm.trans
    ((congrArg (scalar (pointed Z pt)) (t x)).trans (q _)),?_,?_⟩
  · intro χ
    refine (t _).trans ?_
    change e (T.mark χ,1) = _
    have h := r χ 1
    rw [map_one,map_one] at h
    exact h
  · apply centralizes_images (C := pointed Z pt) (E := S.P) (D := D) L j
    intro x y
    obtain ⟨χ,rfl⟩ := S.label.surjective x
    obtain ⟨z,rfl⟩ := u.surjective y
    have h : mark (C := S.P) (D := pointed Z pt) L (S.label χ) = e (T.mark χ,W.mark χ⁻¹) :=
      (l χ).trans ((congrArg (fun w => p.pairMap (X.chars χ,w))
        (map_inv Y.chars χ).symm).trans (r χ χ⁻¹).symm)
    rw [h,t]
    change polarization (raw k Z.C) (e (T.mark χ,W.mark χ⁻¹)) (e z.val) = 1
    rw [polarization,← map_mul,q,q,q]
    exact (polar_prod T.form W.form (T.mark χ,W.mark χ⁻¹) z.val).trans
      ((T.mem_fiber_iff W _ _).mp z.property χ)

end Base
end CatLib.PointedBraidedFusion