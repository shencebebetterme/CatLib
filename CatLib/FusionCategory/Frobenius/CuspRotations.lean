/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:50:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualActions

/-! # Rotating a root while preserving a prescribed cusp -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


theorem alg_over (h : x ∈ Base k y) [Algebra.IsAlgebraic (Base k x) N] :
    Algebra.IsAlgebraic (Base k y) N := by
  have le : Base k x ≤ Base k y := IntermediateField.adjoin_le_iff.mpr
    (by rintro _ ⟨_,rfl⟩; exact h)
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower (Base k x) (Base k y) N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := Base k x) _

theorem Coord.algebraic (c : Coord x t) [Algebra.IsAlgebraic (Base k x) N]
    (e : y ^ m = t) : Algebra.IsAlgebraic (Base k y) N := by
  have u : Algebra.IsAlgebraic (Base k t) N := by
    rw [Base,← c.field]; infer_instance
  apply alg_over (x := t)
  rw [← e]
  exact pow_mem (adjoin k y) _

theorem shifts [IsAlgClosed N] [Algebra.IsAlgebraic (Base k y) N]
    [Algebra.IsAlgebraic (Base k u) N] (a : Transcendental k y) (v : Transcendental k u)
    (σ : RingAut k) :
    ∃ g : RingAut N, (∀ d, g (algebraMap k N d) = algebraMap k N (σ d)) ∧ g y = u := by
  let f := (aeval (pt u) : MvPolynomial Unit k →ₐ[k] N).toRingHom.comp
    (MvPolynomial.map σ.toRingHom)
  have i : Injective f := (show Injective (aeval (R := k) (pt u)) from ind v).comp
    (MvPolynomial.map_injective σ.toRingHom σ.injective)
  obtain ⟨q,m⟩ := embed_generators (ind a) f i
  have e (d) : q (algebraMap k N d) = algebraMap k N (σ d) := by
    have h := m (C d)
    rw [aeval_C] at h
    exact h.trans (by simp [f])
  have eq : q y = u := by
    have h := m (X ())
    rw [aeval_X] at h
    exact h.trans (by simp [f,pt])
  have c (d : k) : q (((algebraMap k N).comp σ.symm.toRingHom) d) = algebraMap k N d :=
    (e _).trans (congrArg (algebraMap k N) (σ.apply_symm_apply d))
  let _ := q.toAlgebra
  have := algebraic_embedding (y := pt u) q _ c (fun _ => ⟨y,eq⟩)
  have t : Bijective q := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := N) (K := N)
  exact ⟨RingEquiv.ofBijective q t,e,eq⟩

theorem Coord.fixes (c : Coord x t) (g : RingAut N) (e : g t = t) : g x = x := by
  cases c
  · exact e
  · rwa [map_sub,map_one,sub_right_inj] at e
  rwa [map_inv₀,inv_inj] at e

theorem rotate [IsAlgClosed N] [Infinite k] [Algebra.IsAlgebraic (Base k x) N]
    (tr : Transcendental k x) (c : Coord x t) (h : constants k W) (sm : W.valuation t < 1)
    (root : y ^ m = t) (other : u ^ m = t) (σ : RingAut k) :
    ∃ g : RingAut N, (∀ d, g (algebraMap k N d) = algebraMap k N (σ d)) ∧
      g x = x ∧ g y = u ∧ ∀ v, g v ∈ W ↔ v ∈ W := by
  have := c.algebraic (k := k) root
  have := c.algebraic (k := k) other
  have tr' {r : N} (e : r ^ m = t) : Transcendental k r :=
    fun v => c.trans tr (e ▸ v.pow m)
  obtain ⟨a,f,v⟩ := shifts (tr' root) (tr' other) σ
  have j : constants k (W.comap a.toRingHom) := fun d => by
    change a (algebraMap k N d) ∈ W
    rw [f]
    exact h _
  have l {r : N} (e : r ^ m = t) : W.valuation r < 1 := by
    by_contra! b
    rw [← e,map_pow] at sm
    exact sm.not_ge (one_le_pow₀ b)
  have w : (W.comap a.toRingHom).valuation y < 1 := by
    rw [small_preimage,show a.toRingHom y = u from v]
    exact l other
  obtain ⟨d,p⟩ := cusp_conjugate h j (l root) w
  let g := a * d.toRingEquiv
  have gy : g y = u := (congrArg a (fixes_x d)).trans v
  exact ⟨g,fun b => (congrArg a (fixes_scalar d b)).trans (f b),
    c.fixes g (by rw [← root,map_pow,gy,other,root]),gy,p⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
