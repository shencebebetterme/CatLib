/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:17:22 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.CoordinateGauge

/-! # Restriction of regular cochains along scheme maps -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open TensorProduct QuasiBialgebra QuasiBialgebra.Character WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
universe u
variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
variable {B R : Type u} [CommRing B] [HopfAlgebra k B] [CommRing R] [Bialgebra k R]
local notation "D" => WithConv (B →ₐ[k] R)
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)

variable (u : H →ₐ[k] B)

/-- The map of points need not preserve the group law. -/
def pull (a : D) : WithConv (H →ₐ[k] R) := toConv (a.ofConv.comp u)

def onPairs : (T₂)ˣ →* (B ⊗[k] B)ˣ :=
  Units.map (Algebra.TensorProduct.map u u).toMonoidHom

def onTriples : (T₃)ˣ →* (B ⊗[k] (B ⊗[k] B))ˣ :=
  Units.map (Algebra.TensorProduct.map u (Algebra.TensorProduct.map u u)).toMonoidHom

theorem pairs_apply (J : (T₂)ˣ) (a b : D) :
    cochain (onPairs u J) a b = cochain J (pull u a) (pull u b) := by
  apply Units.ext
  suffices h : (eval₂ a b).comp (Algebra.TensorProduct.map u u) =
      eval₂ (pull u a) (pull u b) from DFunLike.congr_fun h J.val
  ext x <;> simp [pull,eval₂]

theorem triples_apply (φ : (T₃)ˣ) (a b c : D) :
    pointValues (onTriples u φ) a b c = pointValues φ (pull u a) (pull u b) (pull u c) := by
  apply Units.ext
  suffices h : (eval₃ a b c).comp (Algebra.TensorProduct.map u
      (Algebra.TensorProduct.map u u)) = eval₃ (pull u a) (pull u b) (pull u c) from
    DFunLike.congr_fun h φ.val
  ext x <;> simp [pull,eval₃,eval₂]

theorem pull_unit (h : ∀ x, Coalgebra.counit (R:=k) (u x) = Coalgebra.counit (R:=k) x) :
    pull u (1 : D) = 1 := by
  apply ofConv_injective
  ext x
  simp [pull, AlgHom.convOne_apply,h]

theorem pull_mul (f : H →ₐc[k] B) (a b : D) :
    pull f.toAlgHom (a*b) = pull f.toAlgHom a * pull f.toAlgHom b :=
  ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib a b f)

/-- Vanishing of the restricted class in regular group cohomology. -/
def TrivialClassOn (ω : CoordinateCocycle k H) (f : H →ₐc[k] B) : Prop :=
  ∃ J, onTriples f.toAlgHom ω.val = boundary J

theorem balanced_of_restriction (ω : CoordinateCocycle k H) (f : H →ₐc[k] B)
    {J : (B ⊗[k] B)ˣ} (h : onTriples f.toAlgHom ω.val = boundary J) : Balanced J := by
  intro R _ _ a b
  have eq := boundary_apply J a 1 b
  rw [← h, triples_apply,pull_unit _ (CoalgHomClass.counit_comp_apply f),
    show pointValues ω.val (pull f.toAlgHom a) 1 (pull f.toAlgHom b) = 1 from
      point_unit ω.quasi rfl _ _] at eq
  symm
  simpa [associatorCoboundary, div_eq_one,mul_comm] using eq.symm

end CatLib.CoordinateCocycle
