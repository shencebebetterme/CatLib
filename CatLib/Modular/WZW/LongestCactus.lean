/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:18:54 +08:00
-/
module

public import CatLib.Modular.WZW.LongestCrossing

/-! # Reversing three type-one modules with the longest-word crossing

Both composites evaluate on the image of a homogeneous tensor under
the quantum Weyl word. Each gives the reversed tensor times the three
pairwise Cartan factors. This identity on the underlying vector spaces
uses no hypothesis about opposition or intertwining.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig WeightModule.Weyl
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
variable {t : DynkinType} {k : ℕ} (X Y Z : t.TypeOneModules k)
set_option quotPrecheck false
local notation "V" A:arg => (A : t.TypeOneModules k).obj.obj.V
local notation "L" => Fin t.rank → ℤ

/-- The quantum Weyl operator for the chosen reduced word. -/
abbrev longestOperator : V X ≃ₗ[ℂ] V X := word X.obj X.property t.longestWord

/-- The crossing on the underlying vector spaces of type-one objects. -/
abbrev longestLinear : V X ⊗[ℂ] V Y ≃ₗ[ℂ] V Y ⊗[ℂ] V X :=
  longestSwap X.property Y.property

private theorem on_word {a b : L} {x : V X} {y : V Y}
    (hx : X.obj.p.proj a x = x) (hy : Y.obj.p.proj b y = y) :
    longestLinear X Y (longestOperator (X ⊗ Y) (x ⊗ₜ[ℂ] y)) =
      t.cartanPhase k (degree (t.quantumDatum k) t.longestWord a)
        (degree (t.quantumDatum k) t.longestWord b) •
      (longestOperator Y y ⊗ₜ[ℂ] longestOperator X x) := by
  have hx' := (word_proj X.property t.longestWord a x).trans
    (congrArg (longestOperator X) hx)
  have hy' := (word_proj Y.property t.longestWord b y).trans
    (congrArg (longestOperator Y) hy)
  change t.cartanSwap k X.obj Y.obj
    (factors X.obj Y.obj X.property Y.property t.longestWord
      (word (X.obj.tensor Y.obj) (WeightModule.HasIntegralWeights.tensor X.property Y.property)
        t.longestWord (x ⊗ₜ[ℂ] y))) = _
  rw [factors_word_tmul]
  exact cartanSwap_of_proj hx' hy'

local notation "α₀" => TensorProduct.assoc ℂ (V X) (V Y) (V Z)
local notation "α₁" => TensorProduct.assoc ℂ (V Z) (V Y) (V X)
local notation "F" => ((longestLinear X Y).toLinearMap.lTensor (V Z)).comp
  (longestLinear (X ⊗ Y) Z).toLinearMap
local notation "G" => (α₁).toLinearMap.comp (((longestLinear Y Z).toLinearMap.rTensor (V X)).comp
  ((longestLinear X (Y ⊗ Z)).toLinearMap.comp (α₀).toLinearMap))

private theorem linear_reverse {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (f : A ⊗[ℂ] B ⊗[ℂ] C →ₗ[ℂ] C ⊗[ℂ] (A ⊗[ℂ] B))
    (g : A ⊗[ℂ] (B ⊗[ℂ] C) →ₗ[ℂ] B ⊗[ℂ] C ⊗[ℂ] A)
    (r : A ⊗[ℂ] B →ₗ[ℂ] B ⊗[ℂ] A) (s : B ⊗[ℂ] C →ₗ[ℂ] C ⊗[ℂ] B)
    (u : A ⊗[ℂ] B ⊗[ℂ] C) (x : A) (y : B) (z : C) (v : A ⊗[ℂ] B) (w : B ⊗[ℂ] C)
    {a b c d : ℂ}
    (hf : f u = a • (z ⊗ₜ[ℂ] v))
    (hg : g (TensorProduct.assoc ℂ A B C u) = b • (w ⊗ₜ[ℂ] x))
    (hr : r v = c • (y ⊗ₜ[ℂ] x)) (hs : s w = d • (z ⊗ₜ[ℂ] y)) (e : a * c = b * d) :
    r.lTensor C (f u) =
      TensorProduct.assoc ℂ C B A (s.rTensor A (g (TensorProduct.assoc ℂ A B C u))) := by
  rw [hf, hg, map_smul, map_smul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    hr, hs, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul,
    TensorProduct.assoc_tmul, smul_smul, smul_smul, e]

private theorem on_triple {a b c : L} {x : V X} {y : V Y} {z : V Z}
    (hx : X.obj.p.proj a x = x) (hy : Y.obj.p.proj b y = y) (hz : Z.obj.p.proj c z = z) :
    F (longestOperator ((X ⊗ Y) ⊗ Z) (x ⊗ₜ[ℂ] y ⊗ₜ[ℂ] z)) =
      G (longestOperator ((X ⊗ Y) ⊗ Z) (x ⊗ₜ[ℂ] y ⊗ₜ[ℂ] z)) := by
  have hα (v : V ((X ⊗ Y) ⊗ Z)) :
      (α₀) (longestOperator ((X ⊗ Y) ⊗ Z) v) = longestOperator (X ⊗ (Y ⊗ Z)) ((α₀) v) :=
    word_natural ((X ⊗ Y) ⊗ Z).property (X ⊗ (Y ⊗ Z)).property t.longestWord (α_ X Y Z).hom.hom v
  have hxy : (X ⊗ Y).obj.p.proj (a+b) (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y :=
    X.obj.proj_tmul Y.obj hx hy
  have hyz : (Y ⊗ Z).obj.p.proj (b+c) (y ⊗ₜ[ℂ] z) = y ⊗ₜ[ℂ] z :=
    Y.obj.proj_tmul Z.obj hy hz
  have hg := congrArg (longestLinear X (Y ⊗ Z)) (hα (x ⊗ₜ[ℂ] y ⊗ₜ[ℂ] z))
  rw [TensorProduct.assoc_tmul] at hg
  exact linear_reverse (A := V X) (B := V Y) (C := V Z)
    (longestLinear (X ⊗ Y) Z).toLinearMap (longestLinear X (Y ⊗ Z)).toLinearMap
    (longestLinear X Y).toLinearMap (longestLinear Y Z).toLinearMap
    (longestOperator ((X ⊗ Y) ⊗ Z) (x ⊗ₜ[ℂ] y ⊗ₜ[ℂ] z))
    (longestOperator X x) (longestOperator Y y) (longestOperator Z z)
    (longestOperator (X ⊗ Y) (x ⊗ₜ[ℂ] y)) (longestOperator (Y ⊗ Z) (y ⊗ₜ[ℂ] z))
    (on_word (X ⊗ Y) Z hxy hz) (hg.trans (on_word X (Y ⊗ Z) hx hyz))
    (on_word X Y hx hy) (on_word Y Z hy hz)
    (by rw [degree_add, degree_add, cartanPhase_add_left, cartanPhase_add_right]; ring)

/-- Either choice of the first pair gives the same reversal of a triple. -/
theorem longestLinear_cactus (v : V ((X ⊗ Y) ⊗ Z)) :
    (longestLinear X Y).toLinearMap.lTensor (V Z) (longestLinear (X ⊗ Y) Z v) =
      (α₁) ((longestLinear Y Z).toLinearMap.rTensor (V X)
        (longestLinear X (Y ⊗ Z) ((α₀) v))) := by
  obtain ⟨w,rfl⟩ := (longestOperator ((X ⊗ Y) ⊗ Z)).surjective v
  suffices e : (F).comp (longestOperator ((X ⊗ Y) ⊗ Z)).toLinearMap =
      (G).comp (longestOperator ((X ⊗ Y) ⊗ Z)).toLinearMap from LinearMap.congr_fun e w
  apply ((X.obj.p.basis.tensorProduct Y.obj.p.basis).tensorProduct Z.obj.p.basis).ext
  rintro ⟨⟨i,j⟩,l⟩
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply]
  exact on_triple X Y Z (a := X.obj.p.degree i) (b := Y.obj.p.degree j)
    (c := Z.obj.p.degree l) (x := X.obj.p.basis i) (y := Y.obj.p.basis j)
    (z := Z.obj.p.basis l) (by simp) (by simp) (by simp)

end CatLib.WZW.DynkinType
