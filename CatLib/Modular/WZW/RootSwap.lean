/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:19:41 +08:00
-/
module

public import CatLib.Modular.WZW.CartanSwap
public import CatLib.Modular.WZW.RootFactor
public import CatLib.HopfAlgebra.Quantum.WeightHighest
public import CatLib.HopfAlgebra.Quantum.RootFactorIntegralTerms

/-! # Interchanging two weight modules along a single root

Composition of the simple-root series, the Cartan operator, and the
tensor flip preserves integral weights and is natural in both modules.
It intertwines the simple raising and lowering operators at that node.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ) (i : Fin t.rank) (X Y : t.WeightModules k)
local notation "D" => t.quantumDatum k
local notation "V" => X.obj.V ⊗[ℂ] Y.obj.V
local notation "W" => Y.obj.V ⊗[ℂ] X.obj.V

/-- A single-root operator with the Cartan normalization of the full lattice. -/
def rootSwap : V ≃ₗ[ℂ] W :=
  (X.simpleRootFactor Y i).trans (t.cartanSwap k X Y)

theorem rootSwap_natural {X' Y' : t.WeightModules k} (f : X ⟶ X') (g : Y ⟶ Y') (z : V) :
    TensorProduct.map g.val.hom.hom f.val.hom.hom (t.rootSwap k i X Y z) =
      t.rootSwap k i X' Y' (TensorProduct.map f.val.hom.hom g.val.hom.hom z) := by
  have h := LinearMap.congr_fun (t.cartanFactor_natural k f g) (X.simpleRootFactor Y i z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, WeightModule.simpleRootFactor_naturality] at h
  simp only [rootSwap, LinearEquiv.trans_apply, cartanSwap]
  rw [h]
  exact TensorProduct.map_comm g.val.hom.hom f.val.hom.hom _

theorem cartanSwap_proj (a : Fin t.rank → ℤ) (z : V) :
    (Y.p.tensor X.p).proj a (t.cartanSwap k X Y z) =
      t.cartanSwap k X Y ((X.p.tensor Y.p).proj a z) := by
  suffices e : (Y.p.tensor X.p).proj a ∘ₗ (t.cartanSwap k X Y).toLinearMap =
      (t.cartanSwap k X Y).toLinearMap ∘ₗ (X.p.tensor Y.p).proj a from LinearMap.congr_fun e z
  apply (X.p.tensor Y.p).basis.ext
  rintro ⟨j,l⟩
  change (Y.p.tensor X.p).proj a (t.cartanSwap k X Y ((X.p.tensor Y.p).basis (j,l))) =
    t.cartanSwap k X Y ((X.p.tensor Y.p).proj a ((X.p.tensor Y.p).basis (j,l)))
  have he : t.cartanSwap k X Y ((X.p.tensor Y.p).basis (j,l)) =
      t.cartanPhase k (X.p.degree j) (Y.p.degree l) • (Y.p.tensor X.p).basis (l,j) := by
    erw [Basis.tensorProduct_apply X.p.basis Y.p.basis, Basis.tensorProduct_apply Y.p.basis X.p.basis]
    exact t.cartanSwap_apply k X Y j l
  have hd : (Y.p.tensor X.p).degree (l,j) = (X.p.tensor Y.p).degree (j,l) :=
    add_comm (Y.p.degree l) (X.p.degree j)
  rw [he, map_smul, WeightBasis.proj_basis, WeightBasis.proj_basis, hd]
  split
  · exact he.symm
  · simp

theorem rootSwap_proj (a : Fin t.rank → ℤ) (z : V) :
    (Y.p.tensor X.p).proj a (t.rootSwap k i X Y z) =
      t.rootSwap k i X Y ((X.p.tensor Y.p).proj a z) := by
  rw [rootSwap, LinearEquiv.trans_apply, LinearEquiv.trans_apply, cartanSwap_proj,
    WeightModule.simpleRootFactor_proj]

/-- Integral homogeneity implies intertwining for every torus generator. -/
theorem rootSwap_torus (j : Fin t.rank) (z : V) :
    t.rootSwap k i X Y ((FiniteModuleRep.tensor X.obj Y.obj).ρ (specialize (D) (torus (D) j)) z) =
    (FiniteModuleRep.tensor Y.obj X.obj).ρ (specialize (D) (torus (D) j)) (t.rootSwap k i X Y z) := by
  let f := t.rootSwap k i X Y
  let A := (FiniteModuleRep.tensor X.obj Y.obj).ρ (specialize (D) (torus (D) j))
  let B := (FiniteModuleRep.tensor Y.obj X.obj).ρ (specialize (D) (torus (D) j))
  suffices e : f.toLinearMap ∘ₗ A = B ∘ₗ f.toLinearMap from LinearMap.congr_fun e z
  apply (X.p.tensor Y.p).basis.ext
  intro b
  let v := (X.p.tensor Y.p).basis b
  let a := (X.p.tensor Y.p).degree b
  have hv : (X.p.tensor Y.p).proj a v = v := by
    rw [show v = _ from rfl, WeightBasis.proj_basis, ite_eq_left (show _ = a from rfl)]
  have hf : (Y.p.tensor X.p).proj a (f v) = f v := (t.rootSwap_proj k i X Y a v).trans (congrArg f hv)
  have h := LinearMap.congr_fun ((Y.p.tensor X.p).projectors.toral a j) (f v)
  change B ((Y.p.tensor X.p).proj a (f v)) = weight ((D).param j) (a j) •
    (Y.p.tensor X.p).proj a (f v) at h
  rw [hf] at h
  change f (A v) = B (f v)
  rw [show A v = weight ((D).param j) (a j) • v from (X.p.tensor Y.p).toral b j, map_smul, h]

/-- On a pair of highest vectors only the Cartan scalar and flip remain. -/
theorem rootSwap_highest {a b : Fin t.rank → ℕ} {x : X.obj.V} {y : Y.obj.V}
    (hx : GradedHighest a X x) (hy : GradedHighest b Y y) :
    t.rootSwap k i X Y (x ⊗ₜ[ℂ] y) =
      t.cartanPhase k (fun j => a j) (fun j => b j) • (y ⊗ₜ[ℂ] x) := by
  rw [rootSwap, LinearEquiv.trans_apply, X.simpleRootFactor_highest Y i hx.toHighest,
    cartanSwap, LinearEquiv.trans_apply, t.cartanFactor_homogeneous k
      (X := X) (Y := Y) hx.support hy.support, map_smul, TensorProduct.comm_tmul]

theorem rootSwap_torusInv (j : Fin t.rank) (z : V) :
    t.rootSwap k i X Y
      ((FiniteModuleRep.tensor X.obj Y.obj).ρ (specialize (D) (torusInv (D) j)) z) =
    (FiniteModuleRep.tensor Y.obj X.obj).ρ (specialize (D) (torusInv (D) j)) (t.rootSwap k i X Y z) := by
  have e : specialize (D) (torus (D) j) * specialize (D) (torusInv (D) j) = 1 :=
    (generator_relations (D)).inv_right j
  have f : specialize (D) (torusInv (D) j) * specialize (D) (torus (D) j) = 1 :=
    (generator_relations (D)).inv_left j
  have h := t.rootSwap_torus k i X Y j
    ((FiniteModuleRep.tensor X.obj Y.obj).ρ (specialize (D) (torusInv (D) j)) z)
  rw [← Module.End.mul_apply, ← map_mul, e, map_one, Module.End.one_apply] at h
  rw [h, ← Module.End.mul_apply, ← map_mul, f, map_one, Module.End.one_apply]

/-- Interchange the entire torus-adjusted coproduct in either direction. -/
theorem cartanSwap_twisted (s : Half) (n : ℕ) (z : V) :
    t.cartanSwap k X Y (X.obj.tensorAction Y.obj (RootFactor.twisted (D) s i n) z) =
      (FiniteModuleRep.tensor Y.obj X.obj).ρ (dp (D) s i n) (t.cartanSwap k X Y z) := by
  change _ = Y.obj.tensorAction X.obj (specializedCoproduct (D) (dp (D) s i n))
    (t.cartanSwap k X Y z)
  cases s with
  | pos =>
    rw [RootFactor.twisted_pos, coproduct_pos, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    rintro ⟨r,u⟩ _
    simp only [Prod.swap, cartanSwap_raise, neg_mul, mul_comm (u : ℤ)]
  | neg =>
    rw [RootFactor.twisted_neg, coproduct_neg, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    rintro ⟨r,u⟩ _
    simp only [Prod.swap, cartanSwap_lower, neg_mul, mul_comm (u : ℤ)]

end CatLib.WZW.DynkinType
