/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:49:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.WordBasis
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction

/-! # Character products on the iterated coproduct -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.Cyclic
open CategoryTheory MonoidalCategory FiniteModuleRep HigherIndicator.Words
open FusionCenter FusionCenter.PivotalPair Module
open scoped TensorProduct Fin.NatCast
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u v
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
local notation "T" => tensorPowerObject
variable {ι : Type v}
local notation "L" => regular k H
open QuantumDouble

variable (X : FiniteModuleRep k H)

/-- Apply the i-th regular tensor factor to the i-th vector. -/
def act : (m : ℕ) → (Fin m → X.V) → ((T) (L) m ⟶ (T) X m)
  | 0, _ => 𝟙 _
  | m+1, v => (regularHomEquiv k H X).symm (v 0) ⊗ₘ act m (Fin.tail v)

theorem act_pure (m : ℕ) (v : Fin m → X.V) (x : Fin m → H) :
    (act X m v).hom.hom (pure (L) m x) = pure X m (fun i => X.ρ (x i) (v i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [act,pure,pure]
    change X.ρ (x 0) (v 0) ⊗ₜ[k] (act X m (Fin.tail v)).hom.hom (pure (L) m (Fin.tail x)) = _
    rw [ih]
    rfl

variable (k) in
/-- Iterated coproduct in the same right-associated convention as the tensor word. -/
def delta (m : ℕ) (h : H) : ((T) (L) m).V :=
  ((T) (L) m).ρ h (pure (L) m (fun _ => (1 : H)))

theorem act_delta (m : ℕ) (v : Fin m → X.V) (h : H) :
    (act X m v).hom.hom (delta k m h) = ((T) X m).ρ h (pure X m v) := by
  rw [delta,(act X m v).comm,act_pure]
  simp

variable [Fintype ι] [DecidableEq ι] (b : Basis ι k X.V)
    {n : ℕ} [NeZero n] (r : ℤ)

/-- The multilinear integrand in (7.3), as a single functional on tensors. -/
def cycles (n : ℕ) [NeZero n] (r : ℤ) : Module.Dual k ((T) (L) n).V :=
  ∑ v : Fin n → ι, (basis X b n).coord v ∘ₗ
    (act X n (b ∘ v ∘ shift n r)).hom.hom

/-- Multiply in order along each cycle, take its character, then multiply
the character values across the cycles. -/
def products (χ : H → k) (x : Fin n → H) : k :=
  ∏ a : Fin (count n r), χ (List.ofFn (fun j => x (slot n r a j))).prod

def chi (h : H) : k := LinearMap.trace k X.V (X.ρ h)

omit [DecidableEq ι] in
theorem cycles_pure (x : Fin n → H) :
    cycles X b n r (pure (L) n x) = products r (chi X) x := by
  classical
  let A := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp X.ρ
  have h := traces r (fun i => A (x i))
  rw [cycles,LinearMap.sum_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [LinearMap.comp_apply,act_pure,Basis.coord_apply,coeff_pure]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (LinearMap.toMatrix_apply b b (X.ρ (x i)) (v i) (v (shift n r i))).symm
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [chi,LinearMap.trace_eq_matrix_trace k b]
    change _ = (A (List.ofFn (fun j => x (slot n r a j))).prod).trace
    rw [map_list_prod,List.map_ofFn]
    rfl

omit [DecidableEq ι] in
theorem cycles_delta (h : H) :
    cycles X b n r (delta k n h) = ∑ v : Fin n → ι,
      (basis X b n).repr (((T) X n).ρ h (basis X b n (v ∘ shift n r))) v := by
  rw [cycles,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [LinearMap.comp_apply,act_delta,basis_pure,Basis.coord_apply]

omit [DecidableEq ι] in
theorem unique {f : Module.Dual k ((T) (L) n).V}
    (hf : ∀ x : Fin n → H, f (pure (L) n x) = products r (chi X) x) :
    f = cycles X b n r := by
  apply (basis (L) (Module.finBasis k H) n).ext
  intro v
  rw [basis_pure,hf,cycles_pure]

end CatLib.HopfIndicator.Cyclic
