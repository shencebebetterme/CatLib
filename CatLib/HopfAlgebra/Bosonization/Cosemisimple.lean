/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:16:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Semisimple

/-! # Cosemisimplicity of a bosonization -/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld.Bosonization
open Coalgebra OrderedPresentation
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H V : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring V] [Algebra k V] [Coalgebra k V] (b : BraidedHopfAlgebra k H V)

local notation "A" => Smash b
open IntegralPairing WithConv Module
local notation "U" => WithConv (Dual k V)
local notation "W" => WithConv (Dual k H)
local notation "F" => WithConv (Dual k (Smash b))

def dualAugmentation : U →ₐ[k] k :=
  AlgHom.ofLinearMap ((LinearMap.applyₗ (R := k) (1 : V)).comp
    (WithConv.linearEquiv k (Dual k V)).toLinearMap)
    (by change counit (R := k) (1 : V) = 1; exact b.counit_one)
    (fun f g => by
      change LinearMap.mul' k k (TensorProduct.map f.ofConv g.ofConv (comul (1 : V))) =
        f.ofConv 1 * g.ofConv 1
      rw [b.comul_one]
      rfl)

def fromV : U →ₐ[k] F := (forget b).convPrecomp
def fromH : W →ₐ[k] F := (projection b).toCoalgHom.convPrecomp

theorem fromV_mul {m : U} (hm : m ∈ rightIntegrals (dualAugmentation b))
    (f : F) (x : V) (h : H) :
    (fromV b m * f).ofConv (j b x * i b h) = f.ofConv (i b h) * m.ofConv x := by
  let g := toConv (f.ofConv ∘ₗ LinearMap.mulRight k (i b h) ∘ₗ (j b).toLinearMap)
  let r := ℛ k x
  have e := congrArg (fun z : U => z.ofConv x) (hm g)
  change (m*g).ofConv x = f.ofConv (j b 1 * i b h) * m.ofConv x at e
  rw [map_one,one_mul,r.convMul_apply] at e
  change LinearMap.mul' k k (TensorProduct.map (m.ofConv ∘ₗ p b) f.ofConv
    (comul (j b x * i b h))) = _
  rw [← LinearMap.map_rTensor,p_first b x h r,map_sum,map_sum]
  exact e

variable [FiniteDimensional k H] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
theorem fromH_mul {n : W} (hn : n ∈ rightIntegrals (dualCounit k H))
    (f : F) (h : H) :
    (fromH b n * f).ofConv (i b h) = f.ofConv 1 * n.ofConv h := by
  let g := toConv (f.ofConv ∘ₗ (i b).toLinearMap)
  let r := ℛ k h
  have e := congrArg (fun z : W => z.ofConv h) (hn g)
  change (n*g).ofConv h = f.ofConv (i b 1) * n.ofConv h at e
  rw [map_one,r.convMul_apply] at e
  change LinearMap.mul' k k (TensorProduct.map (n.ofConv ∘ₗ (π b).toLinearMap) f.ofConv
    (coproduct b (i b h))) = _
  rw [coproduct_i,I_apply b h r,map_sum,map_sum]
  simp only [TensorProduct.map_tmul,LinearMap.comp_apply,AlgHom.toLinearMap_apply,π_i]
  exact e

theorem dual_integral {m : U} (hm : m ∈ rightIntegrals (dualAugmentation b))
    {n : W} (hn : n ∈ rightIntegrals (dualCounit k H)) :
    fromV b m * fromH b n ∈ rightIntegrals (dualCounit k (A)) := by
  intro f
  rw [mul_assoc]
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  induction a using induction b with
  | prod x h =>
    change _ = f.ofConv 1 * (fromV b m * fromH b n).ofConv (j b x * i b h)
    rw [fromV_mul b hm,fromV_mul b hm,fromH_mul b hn,mul_assoc]
    change _ = f.ofConv 1 * (n.ofConv (π b (i b h)) * m.ofConv x)
    rw [π_i]
  | add s t hs ht => simp only [map_add,hs,ht]

theorem dual_semisimple_iff (K : Type u) [AddCommGroup K] [Module k K]
    [Coalgebra k K] [FiniteDimensional k K] :
    IsCosemisimpleCoalgebra k K ↔ IsSemisimpleRing (WithConv (Dual k K)) := by
  let : FiniteDimensional k (WithConv (Dual k K)) :=
    Module.Finite.equiv (WithConv.linearEquiv k (Dual k K)).symm
  let : IsArtinianRing (WithConv (Dual k K)) :=
    IsArtinianRing.of_finite k (WithConv (Dual k K))
  rw [cosemisimple_iff_jacobson_eq_bot,IsArtinianRing.isSemisimpleRing_iff_jacobson]

theorem cosemisimple (cv : IsCosemisimpleCoalgebra k V) (ch : IsCosemisimpleCoalgebra k H) :
    IsCosemisimpleCoalgebra k (Smash b) := by
  have : IsSemisimpleRing (U) := (dual_semisimple_iff V).mp cv
  have : IsSemisimpleRing (W) := (dual_semisimple_iff H).mp ch
  obtain ⟨m,hm,nm⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (dualAugmentation b)
  obtain ⟨n,hn,nn⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (dualCounit k H)
  have hm' := (hasCoincidentIntegrals_of_isSemisimpleRing _).le hm
  have hn' := (hasCoincidentIntegrals_of_isSemisimpleRing _).le hn
  let := QuantumDouble.dualCopHopfAlgebra k (A)
  let : FiniteDimensional k (F) := Module.Finite.equiv
    (WithConv.linearEquiv k (Dual k (A))).symm
  apply (dual_semisimple_iff (A)).mpr
  apply maschke_right (k := k) (F) (dual_integral b hm' hn')
  change (fromV b m * fromH b n).ofConv 1 = 1
  have e := fromV_mul b hm' (fromH b n) 1 1
  rw [map_one,map_one,one_mul] at e
  rw [e]
  change n.ofConv (π b 1) * m.ofConv 1 = 1
  change m.ofConv 1 = 1 at nm
  change n.ofConv 1 = 1 at nn
  rw [map_one,nm,nn,one_mul]

end CatLib.YetterDrinfeld.Bosonization
