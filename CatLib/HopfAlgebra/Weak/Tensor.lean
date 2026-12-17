/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:13:48 +08:00
-/
module

public import CatLib.HopfAlgebra.Weak.Basic
public import CatLib.HopfAlgebra.QuasiRep.GaugeAction

/-! # The tensor product of representations of a weak bialgebra

Following EGNO Exercise 7.23.5, Δ acts on the ordinary tensor product, but
its unit projects onto a subspace. Restricting to that image gives a unital
representation. The restricted map on morphisms is the ordinary tensor map.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [Coalgebra k A]
local notation "Δ" => Coalgebra.comul (R := k) (A := A)

namespace WeakBialgebra

/-- The image of Δ(1) on the ordinary tensor product. -/
def tensorSpace (M N : FiniteModuleRep k A) : Submodule k (M.V ⊗[k] N.V) :=
  LinearMap.range (M.tensorAction N ((Δ) 1))

theorem map_mem_tensorSpace {M M' N N' : FiniteModuleRep k A}
    (f : M ⟶ M') (g : N ⟶ N') {z : M.V ⊗[k] N.V} (hz : z ∈ tensorSpace M N) :
    TensorProduct.map f.hom.hom g.hom.hom z ∈ tensorSpace M' N' := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨TensorProduct.map f.hom.hom g.hom.hom x,
    DFunLike.congr_fun (QuasiBialgebra.tensorAction_naturality ((Δ) 1) f g) x⟩

end WeakBialgebra

namespace IsWeakBialgebra
open WeakBialgebra
variable (h : IsWeakBialgebra k A) (M N : FiniteModuleRep k A)

include h in
theorem act_mem_tensorSpace (a : A) (z : M.V ⊗[k] N.V) :
    M.tensorAction N ((Δ) a) z ∈ tensorSpace M N := by
  refine ⟨M.tensorAction N ((Δ) a) z, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, ← h.comul_mul, one_mul]

include h in
theorem act_one_tensorSpace {z : M.V ⊗[k] N.V} (hz : z ∈ tensorSpace M N) :
    M.tensorAction N ((Δ) 1) z = z := by
  obtain ⟨x, rfl⟩ := hz
  rw [← Module.End.mul_apply, ← map_mul, ← h.comul_mul, one_mul]

/-- The action of a weak bialgebra on the image of Δ(1). -/
def tensor : FiniteModuleRep k A where
  V := ModuleCat.of k (tensorSpace M N)
  ρ := {
    toFun := fun a => (M.tensorAction N ((Δ) a)).restrict
      (fun z _ => h.act_mem_tensorSpace M N a z)
    map_zero' := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      change M.tensorAction N ((Δ) 0) x.val = 0
      rw [map_zero, map_zero]; rfl
    map_add' a b := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      change M.tensorAction N ((Δ) (a + b)) x.val =
        M.tensorAction N ((Δ) a) x.val + M.tensorAction N ((Δ) b) x.val
      rw [map_add, map_add]; rfl
    map_one' := LinearMap.ext fun x => Subtype.ext (h.act_one_tensorSpace M N x.property)
    map_mul' a b := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      change M.tensorAction N ((Δ) (a * b)) x.val =
        M.tensorAction N ((Δ) a) (M.tensorAction N ((Δ) b) x.val)
      rw [h.comul_mul, map_mul]; rfl
    commutes' r := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      change M.tensorAction N ((Δ) (algebraMap k A r)) x.val = r • x.val
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
        LinearMap.smul_apply, h.act_one_tensorSpace M N x.property] }

theorem tensor_ρ (a : A) (x : tensorSpace M N) :
    ((h.tensor M N).ρ a x).val = M.tensorAction N ((Δ) a) x.val := rfl

variable {M N} {M' N' : FiniteModuleRep k A}

/-- The ordinary tensor product of intertwiners restricts to the two images. -/
def tensorMap (f : M ⟶ M') (g : N ⟶ N') : h.tensor M N ⟶ h.tensor M' N' where
  hom := ModuleCat.ofHom ((TensorProduct.map f.hom.hom g.hom.hom).restrict
    (fun _ hz => map_mem_tensorSpace f g hz))
  comm a x := Subtype.ext
    (DFunLike.congr_fun (QuasiBialgebra.tensorAction_naturality ((Δ) a) f g).symm x.val)

theorem tensorMap_apply (f : M ⟶ M') (g : N ⟶ N') (x : tensorSpace M N) :
    ((h.tensorMap f g).hom.hom x).val = TensorProduct.map f.hom.hom g.hom.hom x.val := rfl

end IsWeakBialgebra
end CatLib
