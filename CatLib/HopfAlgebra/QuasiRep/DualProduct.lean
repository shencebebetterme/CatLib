/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:19:01 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.DualRestriction
public import CatLib.HopfAlgebra.QuantumDouble.PresentationQuotient
public import CatLib.HopfAlgebra.QuasiRep.Multiplication

/-! # The dual multiplication test for exact factorization -/

@[expose] public section
noncomputable section
namespace CatLib
open Module Coalgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8192
universe u

namespace QuasiBialgebra
variable {k A B C : Type u} [Field k] [Ring A] [Ring B] [Ring C]
    [Algebra k A] [Algebra k B] [Algebra k C]
    {Q : QuasiBialgebra k A} {P : QuasiBialgebra k B} {R : QuasiBialgebra k C}
    (f : Q.Hom P) (g : Q.Hom R) [FiniteDimensional k B] [FiniteDimensional k C]

/-- Ordered product in the dual, where multiplication need not be associative. -/
def dualProduct : Dual k B ⊗[k] Dual k C →ₗ[k] Dual k A :=
  (pairMap f g).toLinearMap.dualMap ∘ₗ (TensorProduct.dualDistribEquiv k B C).toLinearMap

theorem dualProduct_apply (p : Dual k B) (q : Dual k C) (x : A) :
    dualProduct f g (p ⊗ₜ[k] q) x =
      FiniteDual.pair (p.comp f.toAlgHom.toLinearMap) (q.comp g.toAlgHom.toLinearMap)
        (Q.delta x) := by
  change TensorProduct.dualDistribEquiv k B C (p ⊗ₜ[k] q)
    (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap (Q.delta x)) = _
  generalize Q.delta x = t
  induction t with
  | add _ _ h j => simp only [map_add,h,j]
  | tmul x y => simp [mul_comm]

/-- Basak–Gelaki, Remark 4.3. -/
theorem dualProduct_iff :
    Function.Bijective (dualProduct f g) ↔ Function.Bijective (pairMap f g) := by
  change Function.Bijective ((pairMap f g).toLinearMap.dualMap ∘
    (TensorProduct.dualDistribEquiv k B C)) ↔ _
  rw [EquivLike.bijective_comp, LinearMap.dualMap_bijective_iff]
  rfl

end QuasiBialgebra

namespace QuantumDouble
attribute [local instance] dualHopfAlgebra
variable {k A B C : Type u} [Field k] [Ring A] [Ring B] [Ring C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
    (f : A →ₐc[k] B) (g : C →ₐc[k] B)
local notation "U" => WithConv (Dual k A)
local notation "V" => WithConv (Dual k B)
local notation "W" => WithConv (Dual k C)

/-- The two projections of the dual. -/
def dualProjection : (V) →ₐ[k] (U) ⊗[k] (W) :=
  (Algebra.TensorProduct.map (transpose f).toAlgHom (transpose g).toAlgHom).comp
    (Bialgebra.comulAlgHom k (V))

def pairFactors (k A C : Type u) [Field k] [Ring A] [Ring C] [Algebra k A] [Algebra k C]
    [FiniteDimensional k A] [FiniteDimensional k C] :
    WithConv (Dual k A) ⊗[k] WithConv (Dual k C) ≃ₗ[k] Dual k (A ⊗[k] C) :=
  (TensorProduct.congr (WithConv.linearEquiv k _) (WithConv.linearEquiv k _)).trans
    (TensorProduct.dualDistribEquiv k A C)

theorem paired_projection (p : V) (x : A) (y : C) :
    pairFactors k A C (dualProjection f g p) (x ⊗ₜ[k] y) = p.ofConv (f x * g y) := by
  change pairFactors k A C (TensorProduct.map (pull f) (pull g) (comul (R:=k) p)) _ = _
  rw [dual_comul,← dualComul_apply k B]
  generalize dualComul k B p = z
  induction z with
  | add _ _ h j => simp only [map_add,LinearMap.add_apply,h,j]
  | tmul a b =>
    rw [TensorProduct.map_tmul, dualPair_tmul]
    simp [pairFactors, mul_comm, pull_apply, -Hopf.Dual.ofConv_apply]

local notation "L" => OrderedPresentation.ordered f.toAlgHom g.toAlgHom

theorem dualProjection_iff :
    Function.Bijective (dualProjection f g) ↔ Function.Bijective (L) := by
  have h : pairFactors k A C ∘ dualProjection f g =
      (L).dualMap ∘ WithConv.linearEquiv k (Dual k B) := by
    funext p
    exact TensorProduct.ext' (paired_projection f g p)
  rw [← EquivLike.comp_bijective (dualProjection f g) (pairFactors k A C),h,
    EquivLike.bijective_comp,LinearMap.dualMap_bijective_iff]

end QuantumDouble
end CatLib
