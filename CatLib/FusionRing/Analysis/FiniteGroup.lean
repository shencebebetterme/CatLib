/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:51:58 +08:00
-/
module

public import CatLib.FusionRing.BasedExamples
public import CatLib.FusionRing.Analysis.GroupDiagonal

/-! # Finite group rings with arbitrary Fourier weights

Use the ordinary integral group basis after scalar extension.
All atoms have dimension one. The construction with weights one
has both Young properties, without an abelian group assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra.FiniteGroup
open TensorProduct
open scoped Classical TensorProduct ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (G : Type*) [Group G]

abbrev Carrier (G : Type*) [Group G] := ℂ ⊗[ℤ] MonoidAlgebra ℤ G

scoped instance integralStar : StarRing (MonoidAlgebra ℤ G) := (groupRingBased G).integralStar

scoped instance complexStar : StarModule ℂ (Carrier G) :=
  BasedRingData.complexStarModule (A := MonoidAlgebra ℤ G)

def basis : Module.Basis G ℂ (Carrier G) := (groupRingBased G).basis.baseChange ℂ

variable {G}
local notation "b" => basis G

theorem product (i j : G) : b i * b j = b (i*j) := by
  have g : (groupRingBased G).basis i * (groupRingBased G).basis j =
      (groupRingBased G).basis (i*j) := by simp [groupRingBased,groupRingBasis,
        MonoidAlgebra.single_mul_single]
  simp only [basis,Module.Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,g]

theorem inverse (i : G) : star (b i) = b i⁻¹ := by
  have g : star ((groupRingBased G).basis i) = (groupRingBased G).basis i⁻¹ :=
    (groupRingBased G).anti_basis i
  simp only [basis,Module.Basis.baseChange_apply,star_tmul,star_one,g]

variable (G)

def fusion : FusionAlgebraBasis G (Carrier G) where
  basis := basis G
  unit := 1
  basis_unit := by rw [basis,Module.Basis.baseChange_apply,
    show (groupRingBased G).basis 1 = 1 from rfl,Algebra.TensorProduct.one_def]
  dual := Equiv.inv G
  star_basis := inverse
  nonneg i j k := by rw [product,Module.Basis.repr_self_apply]; split <;> simp
  unit_coeff i j := by
    rw [product,Module.Basis.repr_self_apply]
    simp [mul_eq_one_iff_eq_inv]

def unitWeights : (fusion G).Weights where
  value _ := 1
  pos _ := zero_lt_one
  dual _ := rfl
  unit := rfl

variable [Fintype G]

scoped instance finite : FiniteDimensional ℂ (Carrier G) := Module.Finite.of_basis (basis G)

def standard := (unitWeights G).bialgebra

theorem multiplicative : (standard G).weights.Multiplicative := by
  have k : (standard G).fusionBasis.basis = b := by
    apply DFunLike.ext
    exact fun i => ((standard G).atomBasis_apply i).trans ((unitWeights G).bialgebra_atom i)
  intro i j
  change (standard G).weight i * (standard G).weight j =
    ∑ k, (standard G).fusionBasis.coeff i j k * (standard G).weight k
  have l (i : G) : (standard G).weight i = 1 := (unitWeights G).bialgebra_weight i
  simp [FusionAlgebraBasis.coeff,k,product,Finsupp.single_apply,apply_ite Complex.re,l]

variable {G}

theorem atom_product (w : (fusion G).Weights) (i j : G) :
    star (w.bialgebra.atom i) * w.bialgebra.atom j = w.bialgebra.atom (i⁻¹*j) := by
  rw [w.bialgebra_atom,w.bialgebra_atom,w.bialgebra_atom]
  exact (congrArg (· * b j) (inverse i)).trans (product _ _)

theorem dualYoung : (standard G).DualYoung :=
  (standard G).dualYoung_group (atom_product _) (fun i => (unitWeights G).bialgebra_weight i)

end CatLib.FusionBialgebra.FiniteGroup
