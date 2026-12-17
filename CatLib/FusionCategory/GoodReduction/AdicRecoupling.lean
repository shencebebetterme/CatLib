/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:49:21 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.SmallRecoupling
public import CatLib.AlgebraicGeometry.MixedFormalRigidity
public import CatLib.FusionCategory.Deformation.AssociatorAlgebra

/-! # Lifting normalized recouplings through the adic tower -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.Affine.LiftsResidueTangents
set_option maxHeartbeats 850000

variable {I M R k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [CommRing R] [Field k] [Algebra R k]
    (x : R →ₐ[R] k) (surj : Function.Surjective x)

local notation "𝔪" => RingHom.ker x

include surj in
private theorem first_quotient : Function.Bijective (residue x 1 one_ne_zero).toRingHom := by
  constructor
  · intro a b hab
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq,pow_one,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact hab
  · intro a
    obtain ⟨b,rfl⟩ := surj a
    exact ⟨modPow x 1 b,rfl⟩

include surj in
/-- If the special fiber has normalized fourth-degree exactness, every
associator lifts over a complete local base with that residue field. -/
theorem adic_lift [IsAdicComplete (𝔪) R] (D : N.Recoupling k)
    (hn : Normalized N D.F) (he : Exact N D.F) :
    ∃ A : N.Recoupling R, A.map x.toRingHom = D := by
  let L (n : ℕ) := {A : N.Recoupling (R ⧸ 𝔪 ^ n) //
    Normalized N A.F ∧ ∀ h : n ≠ 0, A.map (residue x n h).toRingHom = D}
  have h0 : Subsingleton ((R ⧸ 𝔪 ^ 0)) := by simp
  let zero : N.Recoupling (R ⧸ 𝔪 ^ 0) := {
    F := 0
    G := 0
    supportF := by intros;contradiction
    supportG := by intros;contradiction
    rows := by intros;apply Subsingleton.elim
    columns := by intros;apply Subsingleton.elim
    triangle := by intros;apply Subsingleton.elim
    pentagon := by intros;apply Subsingleton.elim }
  let init : L 0 := ⟨zero,by constructor <;> intros <;> apply Subsingleton.elim,fun h => (h rfl).elim⟩
  have step (n : ℕ) (u : L n) :
      ∃ v : L (n+1), v.val.map (reduce x n.le_succ).toRingHom = u.val := by
    by_cases hz : n = 0
    · subst n
      let e := RingEquiv.ofBijective (residue x 1 one_ne_zero).toRingHom (first_quotient x surj)
      let s := e.symm.toRingHom
      have ns : Normalized N (D.map s).F := by
        constructor
        · intro a b c i hi q
          simp [Rules.Recoupling.map,hn.first a b c i hi q,apply_ite s]
        · intro a b c i hi q
          exact (D.map s).triangle a b c i hi q
      refine ⟨⟨D.map s,ns,?_⟩,recoupling_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
      intro h
      apply recoupling_ext <;> funext a b c d p q
      · exact e.apply_symm_apply (D.F a b c d p q)
      · exact e.apply_symm_apply (D.G a b c d p q)
    · have onto : Function.Surjective (reduce x n.le_succ).toRingHom := by
        intro a
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨modPow x (n+1) a,rfl⟩
      obtain ⟨v,hv,hvn⟩ := lift_small (r := (residue x n hz).toRingHom)
        (small x surj hz) onto u.val u.property.1 (by rw [u.property.2 hz]; exact he)
      refine ⟨⟨v,hvn,?_⟩,hv⟩
      intro h
      rw [← residue_reduce x n.le_succ hz h]
      change (v.map (reduce x n.le_succ).toRingHom).map (residue x n hz).toRingHom = D
      rw [hv,u.property.2 hz]
  choose stepFn compat using step
  let g : ∀ n, L n := Nat.rec init stepFn
  let f (n : ℕ) := (g n).val.specialize R
  have hc {m n : ℕ} (h : m ≤ n) : (reduce x h).comp (f n) = f m := by
    induction n,h using Nat.le_induction with
    | base =>
      apply AlgHom.ext
      intro a
      obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f m a)
      rw [AlgHom.comp_apply,← hb]
      rfl
    | succ n h ih =>
      have hs : (reduce x n.le_succ).comp (f (n+1)) = f n := by
        apply (N.associatorAlgebraEquiv R _).injective
        rw [N.associatorAlgebraEquiv_comp]
        change ((N.associatorAlgebraEquiv R _)
          ((N.associatorAlgebraEquiv R _).symm (g (n+1)).val)).map _ =
          (N.associatorAlgebraEquiv R _) ((N.associatorAlgebraEquiv R _).symm (g n).val)
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
        exact compat n (g n)
      simp only [reduce] at hs ih ⊢
      rw [← Ideal.Quotient.factorₐ_comp R
        (Ideal.pow_le_pow_right n.le_succ) (Ideal.pow_le_pow_right h),AlgHom.comp_assoc,hs,ih]
  let u := IsAdicComplete.liftAlgHom (𝔪) f hc
  have hu : (modPow x 1).comp u = f 1 := IsAdicComplete.mkₐ_comp_liftAlgHom _ _ hc 1
  refine ⟨N.associatorAlgebraEquiv R R u,?_⟩
  rw [← N.associatorAlgebraEquiv_comp]
  change N.associatorAlgebraEquiv R k ((residue x 1 one_ne_zero).comp ((modPow x 1).comp u)) = _
  rw [hu,N.associatorAlgebraEquiv_comp]
  have e : N.associatorAlgebraEquiv R _ (f 1) = (g 1).val :=
    (N.associatorAlgebraEquiv R _).apply_symm_apply _
  rw [e,(g 1).property.2]

end CatLib.FusionMultiplicity.PentagonCoordinates
