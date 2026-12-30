/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:26:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusDescent
public import CatLib.HopfAlgebra.Quantum.HighestExistence
public import CatLib.HopfAlgebra.Quantum.GradedSimple

/-! # Simple representations without a chosen grading

At odd order the eigenvalues of the torus and a single binomial at
the period determine the full integral Cartan character on a highest
vector. Comparison with the simple integral model recovers a grading
on the original representation and gives uniqueness.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory Hopf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    [Fintype ι] (hc : D.toCartanDatum.IsFiniteType)
    {a : ι → ℕ} {V W : FiniteModuleRep k (Specialized D)} {x : V.V} {y : W.V}
local notation "μ" => (fun i => (a i : ℤ))

variable (hx : Highest D V (fun i => (a i : ℤ)) x) (nx : x ≠ 0) (hs : IsIrreducibleRep V.ρ)
    (χ : ∀ i, V.ρ (toralBinomial D i 0 l) x = quantumChoose (D.param i) (a i) l • x)
include odd hl hp hc hx nx hs χ

/-- Recover a simple integral grading directly on the given vector space. -/
theorem Highest.exists_grading :
    ∃ (J : Type) (p : WeightBasis D V J), Simple (⟨V,J,p⟩ : WeightModule D) ∧
      GradedHighest a (⟨V,J,p⟩ : WeightModule D) x ∧
      (⟨V,J,p⟩ : WeightModule D).HasIntegralWeights := by
  obtain ⟨X,hX,v,hv,ix⟩ := exists_simple_integral_highest D hc a
  have iv := ix _ _ hv.proj
  have ee := Highest.equiv_of_period odd hl hp hv.toHighest hv.ne_zero iv hx
    (fun i => ⟨_,iv.binomial i 0 (a i) l (add_zero _),χ i⟩) hc hs nx
  obtain ⟨e,ev,he⟩ := ee
  have hχ : HasToralCharacter V μ x := by
    refine ⟨hx.weight,fun i c n t hn => ?_⟩
    have h := he.apply (toralBinomial D i c t) v
    rw [LinearEquiv.coe_coe, ev, iv.binomial i c n t hn, map_smul, ev] at h
    exact h.symm
  have cyc (y : V.V) : ∃ r, V.ρ r x = y := by
    obtain ⟨r,hr⟩ := ix.cyclic v hv.ne_zero (e.symm y)
    refine ⟨r,?_⟩
    have h := he.apply r v
    rw [LinearEquiv.coe_coe,ev,hr,e.apply_symm_apply] at h
    exact h.symm
  obtain ⟨J,p,hp'⟩ := hχ.exists_weightBasis cyc
  let M : WeightModule D := ⟨V,J,p⟩
  have im : M.IntegralWeight μ x := hχ.integralWeight hp'
  have sm : Simple M := by
    obtain ⟨j,_⟩ := Finsupp.support_nonempty_iff.mpr
      ((map_ne_zero_iff _ p.basis.repr.injective).mpr nx)
    apply (WeightModule.simple_iff_submodules M j).mpr
    intro N y hy ny
    exact (hs.2 N.space N.action).resolve_left fun h => ny
      (h ▸ hy : y ∈ (⊥ : Submodule k M.obj.V))
  exact ⟨J,p,sm,Highest.toGradedHighest_of_integral (X := M) odd hl hp hc hx nx im,
    im.generates nx⟩

/-- Uniqueness for simple finite-dimensional representations without a weight basis. -/
theorem Highest.raw_equiv (hy : Highest D W μ y) (ny : y ≠ 0) (ht : IsIrreducibleRep W.ρ)
    (ψ : ∀ i, W.ρ (toralBinomial D i 0 l) y = quantumChoose (D.param i) (a i) l • y) :
    ∃ e : V.V ≃ₗ[k] W.V, e x = y ∧ IsRepHom V.ρ W.ρ e.toLinearMap := by
  have hh := Highest.exists_grading odd hl hp hc hx nx hs χ
  obtain ⟨J,p,sm,hv,iv⟩ := hh
  exact hv.toHighest.equiv_of_period odd hl hp nx (iv _ _ hv.proj) hy
    (fun i => ⟨_,χ i,ψ i⟩) hc ht ny

end CatLib.QuantumGroup.Lusztig
