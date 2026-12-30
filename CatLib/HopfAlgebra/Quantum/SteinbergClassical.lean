/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:18:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SemisimpleFrobenius
public import CatLib.HopfAlgebra.Quantum.Steinberg

/-! # Steinberg tensor product with the classical Serre module -/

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
local notation "bij" => serreComparison_bijective D odd hl pr hc (hc.edge_lt odd hl hg)
local notation "Fr" => quantumFrobenius hc hn odd hl hg hq
local notation "σ" => LieEquiv.ofBijective (serreComparison D odd hl pr) bij
local notation "T" => UniversalEnvelopingAlgebra.bialgCongr (LieEquiv.symm σ)

variable {a b : I → ℕ} {Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.A))} {y : Y.V}

variable (C) in
/-- Weight and raising equations in the Serre presentation. -/
def SerreHighest (b : I → ℕ) (Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.A))) (y : Y.V) : Prop :=
  ∀ i, Y.ρ (UniversalEnvelopingAlgebra.ι k (Serre.genH k C.A i)) y = (b i : k) • y ∧
    Y.ρ (UniversalEnvelopingAlgebra.ι k (Serre.genE k C.A i)) y = 0

local notation "W" => CategoryTheory.Functor.obj (FiniteModuleRep.restrict k (AlgEquiv.toAlgHom (BialgEquiv.toAlgEquiv T))) Y

theorem SerreHighest.period (hy : C.SerreHighest (k := k) b Y y) :
    PeriodHighest D odd hl pr b W y := by
  intro i
  obtain ⟨e,f,_⟩ := serreComparison_gen D odd hl pr i
  have e' : (σ).symm ⁅periodRoot D odd hl pr .pos i,periodRoot D odd hl pr .neg i⁆ =
      Serre.genH k C.A i := (σ).symm_apply_eq.mpr e.symm
  have f' : (σ).symm (periodRoot D odd hl pr .pos i) =
      Serre.genE k C.A i := (σ).symm_apply_eq.mpr f.symm
  change Y.ρ ((T) (UniversalEnvelopingAlgebra.ι k
    ⁅periodRoot D odd hl pr .pos i,periodRoot D odd hl pr .neg i⁆)) y = (b i : k) • y ∧
    Y.ρ ((T) (UniversalEnvelopingAlgebra.ι k (periodRoot D odd hl pr .pos i))) y = 0
  rw [UniversalEnvelopingAlgebra.bialgCongr_ι, e', UniversalEnvelopingAlgebra.bialgCongr_ι, f']
  exact hy i

/-- Transport a highest weight module from the period quotient back to
the classical enveloping algebra. -/
theorem exists_serreHighest_of_period
    {Z : FiniteModuleRep k (UniversalEnvelopingAlgebra k (quotientLie D))} {z : Z.V}
    (hz : PeriodHighest D odd hl pr b Z z) (nz : z ≠ 0) (hs : IsIrreducibleRep Z.ρ) :
    ∃ (Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.A)))
      (y : Y.V), C.SerreHighest (k := k) b Y y ∧ y ≠ 0 ∧ IsIrreducibleRep Y.ρ := by
  let e := UniversalEnvelopingAlgebra.bialgCongr σ
  refine ⟨(FiniteModuleRep.restrict k e.toAlgEquiv.toAlgHom).obj Z, z, ?_, nz,
    hs.comp_surjective (f := e.toAlgEquiv.toAlgHom) e.surjective⟩
  intro i
  change Z.ρ (e (UniversalEnvelopingAlgebra.ι k (Serre.genH k C.A i))) z = (b i : k) • z ∧
    Z.ρ (e (UniversalEnvelopingAlgebra.ι k (Serre.genE k C.A i))) z = 0
  have eH : (σ) (Serre.genH k C.A i) =
      ⁅periodRoot D odd hl pr .pos i,periodRoot D odd hl pr .neg i⁆ :=
    (serreComparison_gen D odd hl pr i).1
  have eE : (σ) (Serre.genE k C.A i) = periodRoot D odd hl pr .pos i :=
    (serreComparison_gen D odd hl pr i).2.1
  rw [show e = UniversalEnvelopingAlgebra.bialgCongr σ from rfl,
    UniversalEnvelopingAlgebra.bialgCongr_ι, eH, UniversalEnvelopingAlgebra.bialgCongr_ι, eE]
  exact hz i

variable [IsAlgClosed k]

/-- Both tensor orders, with the comparison normalized on highest vectors. -/
theorem steinberg (ha : ∀ i, a i < l)
    {M : WeightModule D} [Simple M] {v : M.obj.V} (hx : GradedHighest a M v)
    (hy : C.SerreHighest (k := k) b Y y) (ny : y ≠ 0) (hσ : IsIrreducibleRep Y.ρ)
    {N : WeightModule D} [Simple N] {z : N.obj.V}
    (hz : Highest D N.obj (fun i => ((a + l • b) i : ℤ)) z) (nz : z ≠ 0)
    (iz : N.IntegralWeight (fun i => ((a + l • b) i : ℤ)) z) :
    ∃ e : N.obj.V ≃ₗ[k] (M.obj.V ⊗[k] Y.V), e z = v ⊗ₜ[k] y ∧
      IsRepHom N.obj.ρ (tensorRep M.obj.ρ (Y.ρ.comp (Fr).toAlgHom)) e.toLinearMap ∧
      IsRepHom N.obj.ρ (tensorRep (Y.ρ.comp (Fr).toAlgHom) M.obj.ρ)
        (e.trans (TensorProduct.comm k M.obj.V Y.V)).toLinearMap := by
  have hs : IsIrreducibleRep (W).ρ :=
    hσ.comp_surjective (f := (T).toAlgEquiv.toAlgHom) (T).surjective
  exact hx.steinberg odd hl pr (hc.edge_lt odd hl hg) hc ha
    (hy.period hc hn odd hl hg hq) ny hs hz nz iz

end CatLib.QuantumGroup.CartanDatum
