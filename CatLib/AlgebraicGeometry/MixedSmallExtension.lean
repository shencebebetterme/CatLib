/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:16:51 +08:00
-/
module

public import CatLib.AlgebraicGeometry.ResidueKernel
public import CatLib.AlgebraicGeometry.SmallExtension
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # Mixed-characteristic lifting over a small extension

A formally smooth parameter space allows a preliminary lift. Compare
its image with the desired point. Their difference defines a point
over a split square-zero extension of the residue field. Solve the
resulting tangent problem and add the correction to the preliminary
lift. No section of the residue homomorphism is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open TrivSqZeroExt
set_option maxHeartbeats 700000

variable {R k A B S T : Type} [CommRing R] [Field k] [CommRing A] [CommRing B]
    [CommRing S] [CommRing T] [Algebra R A] [Algebra R B] [Algebra R k]
    [Algebra R S] [Algebra R T]

/-- Surjectivity of the orbit differential over the special fiber,
tested on arbitrary square-zero extensions of k by vector spaces. -/
def LiftsResidueTangents (f : A →ₐ[R] B) (e : B →ₐ[R] k) : Prop :=
  ∀ (Z : Type) [CommRing Z] [Algebra k Z] (x : Z →ₐ[k] k),
    IsSmallAt x (AlgHom.id k k) →
    letI := ((algebraMap k Z).comp (algebraMap R k)).toAlgebra
    ∀ p : A →ₐ[R] Z, (∀ a, x (p a) = e (f a)) →
      ∃ g : B →ₐ[R] Z, (∀ b, x (g b) = e b) ∧ g.comp f = p

variable {f : A →ₐ[R] B} {e : B →ₐ[R] k} {π : S →ₐ[R] T} {r : T →ₐ[R] k}

/-- Add the tangent correction to the preliminary lift. -/
theorem LiftsResidueTangents.adjust (ht : LiftsResidueTangents f e)
    (h : ResidueKernel π.toRingHom (r.comp π).toRingHom)
    (p : A →ₐ[R] S) (q : B →ₐ[R] S)
    (eq : (r.comp π).comp q = e) (red : π.comp p = π.comp (q.comp f)) :
    ∃ u : B →ₐ[R] S, π.comp u = π.comp q ∧ u.comp f = p := by
  let M := RingHom.ker π.toRingHom
  let := h.moduleKer
  let := h.moduleOpposite
  let := h.central
  let Z := TrivSqZeroExt k M
  let x := fstHom k k M
  let ρ := r.comp π
  have sm (a : S) (b : M) : (ρ a • b : M).val = a * b.val := h.smul_val a b
  have sq (a b : M) : a.val * b.val = 0 :=
    h.small _ _ (by change r (π a.val) = 0; rw [show π a.val = 0 from a.property,map_zero]) b.property
  have small : IsSmallAt x (AlgHom.id k k) := by
    intro u v hu hv
    change u.fst = 0 at hu
    change v.fst = 0 at hv
    ext <;> simp [hu,hv]
  let := ((algebraMap k Z).comp (algebraMap R k)).toAlgebra
  let d (a : A) : M := ⟨p a - q (f a),by
    change π (p a - q (f a)) = 0
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun red a⟩
  let w : A →ₐ[R] Z :=
    { toFun := fun a => (ρ (q (f a)),d a)
      map_zero' := TrivSqZeroExt.ext (by simp) (Subtype.ext (by simp [d]))
      map_one' := TrivSqZeroExt.ext (by simp) (Subtype.ext (by simp [d]))
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext
        · simp; rfl
        · apply Subtype.ext
          change p (a+b) - q (f (a+b)) = (p a - q (f a)) + (p b - q (f b))
          simp only [map_add]
          ring
      map_mul' := by
        intro a b
        apply TrivSqZeroExt.ext
        · simp; rfl
        · apply Subtype.ext
          change p (a*b) - q (f (a*b)) = (ρ (q (f a)) • d b : M).val + (ρ (q (f b)) • d a : M).val
          rw [sm,sm]
          have zero := sq (d a) (d b)
          dsimp [d] at zero ⊢
          simp only [map_mul]
          linear_combination zero
      commutes' := by
        intro t
        apply TrivSqZeroExt.ext
        · change ρ (q (f (algebraMap R A t))) = algebraMap R k t
          rw [f.commutes,q.commutes,ρ.commutes]
        · apply Subtype.ext
          change p (algebraMap R A t) - q (f (algebraMap R A t)) = 0
          rw [f.commutes,q.commutes,p.commutes,sub_self] }
  obtain ⟨u,hu,uf⟩ := ht Z x small w (fun a => DFunLike.congr_fun eq (f a))
  let v (b : B) : M := (u b).snd
  have base (b : B) : (u b).fst = ρ (q b) := (hu b).trans (DFunLike.congr_fun eq b).symm
  have prod (a b : B) : (v (a*b)).val = q a * (v b).val + q b * (v a).val := by
    unfold v
    rw [map_mul,snd_mul,base,base]
    exact congrArg₂ (· + ·) (sm _ _) (sm _ _)
  let t : B →ₐ[R] S :=
    { toFun := fun b => q b + (v b).val
      map_one' := by simp [v]
      map_zero' := by simp [v]
      map_add' := by
        intro a b
        have add : (v (a+b)).val = (v a).val + (v b).val := by
          unfold v
          rw [map_add]
          rfl
        rw [map_add,add]
        ring
      map_mul' := by
        intro a b
        rw [map_mul,prod]
        linear_combination -sq (v a) (v b)
      commutes' := by
        intro a
        rw [q.commutes]
        apply add_eq_left.mpr
        unfold v
        rw [u.commutes]
        rfl }
  refine ⟨t,AlgHom.ext (fun b => ?_),AlgHom.ext (fun a => ?_)⟩
  · change π (q b + (v b).val) = π (q b)
    rw [map_add,show π (v b).val = 0 from (v b).property,add_zero]
  · change q (f a) + ((u (f a)).snd : M).val = p a
    rw [show u (f a) = w a from DFunLike.congr_fun uf a]
    exact add_sub_cancel _ _

/-- Correct an arbitrary lift supplied by formal smoothness. -/
theorem LiftsResidueTangents.lift_small [Algebra.FormallySmooth R B]
    (ht : LiftsResidueTangents f e)
    (h : ResidueKernel π.toRingHom (r.comp π).toRingHom)
    (surj : Function.Surjective π) (p : A →ₐ[R] S) (g : B →ₐ[R] T)
    (eq : r.comp g = e) (red : π.comp p = g.comp f) :
    ∃ u : B →ₐ[R] S, π.comp u = g ∧ u.comp f = p := by
  have nil : IsNilpotent (RingHom.ker π) := by
    refine ⟨2,?_⟩
    change RingHom.ker π ^ 2 = ⊥
    rw [pow_two,eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    exact h.small a b (by change r (π a) = 0; rw [RingHom.mem_ker.mp ha,map_zero]) hb
  let q := Algebra.FormallySmooth.liftOfSurjective g π surj nil
  have qeq : π.comp q = g := AlgHom.ext fun b =>
    Algebra.FormallySmooth.liftOfSurjective_apply g π surj nil b
  obtain ⟨u,hu,uf⟩ := ht.adjust h p q
    (by rw [AlgHom.comp_assoc,qeq,eq]) (by rw [← AlgHom.comp_assoc,qeq,red])
  exact ⟨u,hu.trans qeq,uf⟩

end CatLib.Affine
