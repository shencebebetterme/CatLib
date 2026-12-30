/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:26:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SteinbergClassical
public import CatLib.HopfAlgebra.Quantum.FrobeniusRaw

/-! # Existence and normalized Steinberg tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.CartanDatum
open Lusztig Hopf CategoryTheory TensorProduct
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : kˣ} {l : ℕ} (hc : C.IsFiniteType) (hn : C.IsNormalized)
    (odd : Odd l) (hl : 1 < l) (hg : C.HasFactorG2 → ¬ 3 ∣ l) (hq : IsPrimitiveRoot q l)
local notation "D" => frobeniusDatum hc hn odd hl hg hq
local notation "pr" => hc.primitive_param hn odd hg hq
local notation "Fr" => quantumFrobenius hc hn odd hl hg hq

include hc hn odd hl hg hq in
/-- Descend a simple integral module of highest weight ℓb. -/
theorem exists_simple_serreHighest (b : I → ℕ) :
    ∃ (Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.A)))
      (y : Y.V), C.SerreHighest (k := k) b Y y ∧ y ≠ 0 ∧ IsIrreducibleRep Y.ρ := by
  obtain ⟨X,hX,x,hx,hi⟩ := exists_simple_integral_highest D hc (l • b)
  obtain ⟨Z,z,hz,nz,hs⟩ := hx.exists_periodHighest odd hl pr hc hi (hc.edge_lt odd hl hg)
  exact exists_serreHighest_of_period hc hn odd hl hg hq hz nz hs

variable [IsAlgClosed k]

/-- The two tensor isomorphisms for arbitrary dominant b and restricted a,
for any given simple module of highest weight a + ℓb. -/
theorem steinberg_tensor_product (a b : I → ℕ) (ha : ∀ i, a i < l)
    {N : WeightModule D} [Simple N] {z : N.obj.V}
    (hz : Highest D N.obj (fun i => ((a + l • b) i : ℤ)) z) (nz : z ≠ 0)
    (iz : N.IntegralWeight (fun i => ((a + l • b) i : ℤ)) z) :
    ∃ (M : WeightModule D) (_ : Simple M) (v : M.obj.V)
      (Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.A)))
      (y : Y.V), GradedHighest a M v ∧ M.HasIntegralWeights ∧
      C.SerreHighest (k := k) b Y y ∧ y ≠ 0 ∧ IsIrreducibleRep Y.ρ ∧
      ∃ e : N.obj.V ≃ₗ[k] (M.obj.V ⊗[k] Y.V), e z = v ⊗ₜ[k] y ∧
        IsRepHom N.obj.ρ (tensorRep M.obj.ρ (Y.ρ.comp (Fr).toAlgHom)) e.toLinearMap ∧
        IsRepHom N.obj.ρ (tensorRep (Y.ρ.comp (Fr).toAlgHom) M.obj.ρ)
          (e.trans (TensorProduct.comm k M.obj.V Y.V)).toLinearMap := by
  obtain ⟨M,hM,v,hx,hi⟩ := exists_simple_integral_highest D hc a
  obtain ⟨Y,y,hy,ny,hs⟩ := exists_simple_serreHighest hc hn odd hl hg hq b
  exact ⟨M,hM,v,Y,y,hx,hi,hy,ny,hs,steinberg hc hn odd hl hg hq ha hx hy ny hs hz nz iz⟩

/-- The normalized tensor product formula on given irreducible representations.
The torus and its period binomial suffice to distinguish integral weights.
No choice of grading on either quantum representation is required. -/
theorem steinberg_of_irreducible {a b : I → ℕ} (ha : ∀ i, a i < l)
    {V N : FiniteModuleRep k (Specialized D)} {v : V.V} {z : N.V}
    (hx : Highest D V (fun i => (a i : ℤ)) v) (nv : v ≠ 0) (sv : IsIrreducibleRep V.ρ)
    (χ : ∀ i, V.ρ (toralBinomial D i 0 l) v = quantumChoose ((D).param i) (a i) l • v)
    {Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.A))}
    {y : Y.V} (hy : C.SerreHighest (k := k) b Y y) (ny : y ≠ 0) (sy : IsIrreducibleRep Y.ρ)
    (hz : Highest D N (fun i => ((a + l • b) i : ℤ)) z) (nz : z ≠ 0) (sz : IsIrreducibleRep N.ρ)
    (ψ : ∀ i, N.ρ (toralBinomial D i 0 l) z =
      quantumChoose ((D).param i) ((a + l • b) i) l • z) :
    ∃ e : N.V ≃ₗ[k] (V.V ⊗[k] Y.V), e z = v ⊗ₜ[k] y ∧
      IsRepHom N.ρ (tensorRep V.ρ (Y.ρ.comp (Fr).toAlgHom)) e.toLinearMap ∧
      IsRepHom N.ρ (tensorRep (Y.ρ.comp (Fr).toAlgHom) V.ρ)
        (e.trans (TensorProduct.comm k V.V Y.V)).toLinearMap := by
  obtain ⟨J,p,hM,hm,_⟩ := Highest.exists_grading odd hl pr hc hx nv sv χ
  obtain ⟨K,r,hN,hn',hi⟩ := Highest.exists_grading (a := a + l • b) odd hl pr hc hz nz sz ψ
  exact steinberg hc hn odd hl hg hq (M := ⟨V,J,p⟩) (N := ⟨N,K,r⟩)
    ha hm hy ny sy hz nz (hi _ _ hn'.proj)

end CatLib.QuantumGroup.CartanDatum
