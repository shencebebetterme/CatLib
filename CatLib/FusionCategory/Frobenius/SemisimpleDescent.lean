/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:07:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Descent of semisimplicity from a complex realization

For a subrepresentation over K split its complex span equivariantly and
apply a K-linear retraction of the scalars. This avoids extending K for
each invariant lattice in Burciu–Palcoux–Shen, Corollary 4.5.
-/

public section
namespace CatLib.Frobenius
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G K V W : Type*} [Group G] [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]

theorem semisimple_of_complex_form (ρ : Representation K G V)
    (σ : Representation ℂ G W) (e : ℂ ⊗[K] V ≃ₗ[ℂ] W)
    (he : ∀ g x, e ((ρ g).baseChange ℂ x) = σ g (e x))
    (hs : σ.IsSemisimpleRepresentation) : ρ.IsSemisimpleRepresentation := by
  let a := Algebra.linearMap K ℂ
  obtain ⟨π,hπ⟩ := a.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)
  have one : π 1 = 1 := by
    simpa [a] using LinearMap.congr_fun hπ 1
  let : Module K W := Module.compHom W (algebraMap K ℂ)
  let : IsScalarTower K ℂ W := IsScalarTower.of_compHom K ℂ W
  let i : V →ₗ[K] W := (e.toLinearMap.restrictScalars K) ∘ₗ TensorProduct.mk K ℂ V 1
  let t : ℂ ⊗[K] V →ₗ[K] V := (TensorProduct.lid K V).toLinearMap ∘ₗ
    TensorProduct.map π (LinearMap.id : V →ₗ[K] V)
  let r := t ∘ₗ (e.symm.toLinearMap.restrictScalars K)
  have tr (c : ℂ) (v : V) : r (e (c ⊗ₜ[K] v)) = π c • v := by
    change t (e.symm (e _)) = _
    simp [t]
  have ri (v : V) : r (i v) = v := by
    change r (e (1 ⊗ₜ[K] v)) = v
    rw [tr,one,one_smul]
  have ir (g : G) (v : V) : i (ρ g v) = σ g (i v) := by
    simpa [i] using he g (1 ⊗ₜ[K] v)
  have rr (g : G) (w : W) : r (σ g w) = ρ g (r w) := by
    obtain ⟨x,rfl⟩ := e.surjective w
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul c v => rw [← he,LinearMap.baseChange_tmul,tr,tr,map_smul]
  constructor
  intro U
  let P := Submodule.span ℂ (i '' (U.toSubmodule : Set V))
  let L : Subrepresentation σ := {
    toSubmodule := P
    apply_mem_toSubmodule := by
      intro g w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v,hv,rfl⟩ := hw
        rw [← ir]
        exact Submodule.subset_span ⟨_,U.apply_mem_toSubmodule g hv,rfl⟩
      | zero => rw [map_zero]; exact P.zero_mem
      | add _ _ _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
      | smul _ _ _ hx => rw [map_smul]; exact P.smul_mem _ hx }
  have mem (w : W) (hw : w ∈ P) (c : ℂ) : r (c • w) ∈ U.toSubmodule := by
    induction hw using Submodule.span_induction generalizing c with
    | mem w hw =>
      obtain ⟨v,hv,rfl⟩ := hw
      change r (c • e (1 ⊗ₜ[K] v)) ∈ _
      rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one,tr]
      exact U.toSubmodule.smul_mem _ hv
    | zero => simp
    | add _ _ _ _ hx hy =>
      rw [smul_add,map_add]
      exact U.toSubmodule.add_mem (hx c) (hy c)
    | smul a x _ hx => rw [smul_smul]; exact hx _
  obtain ⟨p,hp,hg⟩ := Constituent.split hs L
  let y : V →ₗ[K] V := r ∘ₗ ((L.toSubmodule.subtype ∘ₗ p).restrictScalars K) ∘ₗ i
  have hy (v : V) : y v ∈ U.toSubmodule := by
    change r (p (i v)) ∈ U.toSubmodule
    simpa only [one_smul] using mem _ (p (i v)).property 1
  have eq (g : G) (v : V) : y (ρ g v) = ρ g (y v) := by
    change r (p (i (ρ g v))) = ρ g (r (p (i v)))
    rw [ir,hg,← rr]
    rfl
  let q := y.codRestrict U.toSubmodule hy
  have ret (u : U.toSubmodule) : q u = u := by
    have m : i u ∈ L.toSubmodule := Submodule.subset_span ⟨u,u.property,rfl⟩
    apply Subtype.ext
    change r (p (i u)) = u.val
    exact (congrArg (fun z : L.toSubmodule => r z.val) (hp ⟨i u,m⟩)).trans (ri u)
  let N : Subrepresentation ρ := {
    toSubmodule := LinearMap.ker q
    apply_mem_toSubmodule := by
      intro g v hv
      have hz : y v = 0 := congrArg Subtype.val (show q v = 0 from hv)
      change q (ρ g v) = 0
      apply Subtype.ext
      change y (ρ g v) = 0
      rw [eq,hz,map_zero] }
  have hc := LinearMap.isCompl_of_proj (f := q) ret
  exact ⟨N,disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩

end CatLib.Frobenius
