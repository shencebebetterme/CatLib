/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:36:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpanningLattice
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Irreducible

/-! # Integral matrix coefficients by minimal rank

Among nonzero operators preserving a full stable additive group take T
of least rank. On the image of T, each T ρ(g) acts as an algebraic
integer scalar. Subtracting an eigenvalue and composing with T would
otherwise give a nonzero operator of smaller rank. The additive group
can be enlarged to absorb the eigenvalue.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V}

omit [Module ℂ V] in
theorem fg_extend {R : Type} [CommRing R] [Module R V]
    {L : Submodule ℤ V} (fg : L.FG) : (Submodule.span R (L : Set V)).FG := by
  obtain ⟨s,hs⟩ := fg
  have h : Submodule.span R (L : Set V) = Submodule.span R (s : Set V) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · change L ≤ (Submodule.span R (s : Set V)).restrictScalars ℤ
      rw [← hs]
      exact Submodule.span_le.mpr Submodule.subset_span
    · rw [← hs]
      exact Submodule.subset_span
  rw [h]
  exact Submodule.fg_span s.finite_toSet

theorem stable_extend {R : Type} [CommRing R] [Algebra R ℂ] [Module R V] [IsScalarTower R ℂ V]
    {L : Submodule ℤ V} {A : End ℂ V} (h : ∀ v ∈ L, A v ∈ L) :
    ∀ v ∈ Submodule.span R (L : Set V), A v ∈ Submodule.span R (L : Set V) := by
  change Submodule.span R (L : Set V) ≤
    (Submodule.span R (L : Set V)).comap (A.restrictScalars R)
  exact Submodule.span_le.mpr fun v hv => Submodule.subset_span (h v hv)

private def Admissible (ρ : Representation ℂ G V) (T : End ℂ V) : Prop :=
  T ≠ 0 ∧ ∃ L : Submodule ℤ V, L.FG ∧ Submodule.span ℂ (L : Set V) = ⊤ ∧
    (∀ g v, v ∈ L → ρ g v ∈ L) ∧ ∀ v ∈ L, T v ∈ L

private theorem reduce {T : End ℂ V} (ok : Admissible ρ T) (g : G)
    {x : ℂ} (hx : IsIntegral ℤ x) (ne : (T * ρ g - x • 1) * T ≠ 0) :
    Admissible ρ ((T * ρ g - x • 1) * T) := by
  obtain ⟨_,L,fg,full,h,k⟩ := ok
  let R := Algebra.adjoin ℤ ({x} : Set ℂ)
  let : Module.Finite ℤ R := Algebra.finite_adjoin_simple_of_isIntegral hx
  let N := Submodule.span R (L : Set V)
  have inc : L ≤ N.restrictScalars ℤ := fun _ hv => Submodule.subset_span hv
  have t := stable_extend (R := R) k
  have a := fun b => stable_extend (R := R) (h b)
  refine ⟨ne,N.restrictScalars ℤ,(fg_extend (R := R) fg).restrictScalars,
    top_unique (full.ge.trans (Submodule.span_mono inc)),a,?_⟩
  intro y hy
  change T (ρ g (T y)) - x • T y ∈ N
  exact N.sub_mem (t _ (a g _ (t y hy)))
    (N.smul_mem (⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩ : R) (t y hy))

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem minimal [Nontrivial V] (h : StableSpan ρ) :
    ∃ T : End ℂ V, Admissible ρ T ∧
      ∀ B : End ℂ V, Admissible ρ B → finrank ℂ (LinearMap.range T) ≤ finrank ℂ (LinearMap.range B) := by
  have ex : ∃ n, ∃ T : End ℂ V, Admissible ρ T ∧ finrank ℂ (LinearMap.range T) = n := by
    obtain ⟨L,fg,full,a⟩ := h
    exact ⟨_,1,⟨one_ne_zero,L,fg,full,a,fun _ hv => hv⟩,rfl⟩
  obtain ⟨T,ok,e⟩ := Nat.find_spec ex
  exact ⟨T,ok,fun B hb => e.trans_le (Nat.find_min' ex ⟨B,hb,rfl⟩)⟩

theorem integral_sandwich [Nontrivial V] (h : StableSpan ρ) :
    ∃ (L : Submodule ℤ V) (T : End ℂ V), T ≠ 0 ∧ L.FG ∧ Submodule.span ℂ (L : Set V) = ⊤ ∧
      (∀ g v, v ∈ L → ρ g v ∈ L) ∧ (∀ v ∈ L, T v ∈ L) ∧
      ∀ g, ∃ x : ℂ, IsIntegral ℤ x ∧ ∀ v, T (ρ g (T v)) = x • T v := by
  obtain ⟨T,ok,minT⟩ := minimal h
  obtain ⟨ne,L,fg,full,a,t⟩ := ok
  refine ⟨L,T,ne,fg,full,a,t,fun g => ?_⟩
  let U := LinearMap.range T
  let A : End ℂ U := T.rangeRestrict.comp ((ρ g).comp U.subtype)
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr
    (mt LinearMap.range_eq_bot.mp ne)
  obtain ⟨x,hx⟩ := End.exists_eigenvalue A
  obtain ⟨u,hu⟩ := hx.exists_hasEigenvector
  have he : (T * ρ g).HasEigenvalue x := by
    apply End.hasEigenvalue_of_hasEigenvector (x := u.val)
    exact ⟨End.mem_eigenspace_iff.mpr (congrArg Subtype.val hu.apply_eq_smul),
      fun hz => hu.2 (Subtype.ext hz)⟩
  have ix := integral_of_stable_span (T := T * ρ g) L fg full (fun v hv => t (ρ g v) (a g v hv)) he
  let B := (T * ρ g - x • 1) * T
  have zero : B = 0 := by
    by_contra nz
    have lo := minT B (reduce (T := T) (ρ := ρ) ⟨ne,L,fg,full,a,t⟩ g ix nz)
    let C : U →ₗ[ℂ] V := (T * ρ g - x • (1 : End ℂ V)).comp U.subtype
    have inc : LinearMap.range B ≤ LinearMap.range C := by
      rintro _ ⟨v,rfl⟩
      exact ⟨T.rangeRestrict v,rfl⟩
    have ker : LinearMap.ker C ≠ ⊥ := by
      intro hz
      have mem : u ∈ LinearMap.ker C := by
        apply LinearMap.mem_ker.mpr
        change (T * ρ g) u.val - x • u.val = 0
        exact sub_eq_zero.mpr (congrArg Subtype.val hu.apply_eq_smul)
      exact hu.2 ((Submodule.mem_bot ℂ).mp (hz ▸ mem))
    have pos : 0 < finrank ℂ (LinearMap.ker C) := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp ker)
    have le := lo.trans (Submodule.finrank_mono inc)
    have dim := C.finrank_range_add_finrank_ker
    change finrank ℂ U ≤ _ at le
    omega
  refine ⟨x,ix,fun v => sub_eq_zero.mp ?_⟩
  exact DFunLike.congr_fun zero v

end CatLib.Frobenius.Constituent
