/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:16:53 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Basic

/-! # Right coideal subalgebras acting by scalars

Natale, Proposition 3.5. The scalar criterion itself holds without
semisimplicity, finite-dimensionality of H, or algebraic closedness.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Coalgebra HopfAlgebra MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

def rightCenter (X : FiniteModuleRep k H) : Subalgebra k H := rightKernel (X ⊗ dual X)

namespace rightCenter
variable {X : FiniteModuleRep k H} {A : Subalgebra k H}

/-- Contraction on the last two factors shows that the operator commutes
with every rank-one endomorphism. -/
theorem scalar {a : H} (h : a ∈ rightCenter X) : ∃ z : k, X.ρ a = z • 1 := by
  rcases subsingleton_or_nontrivial X.V with s | n
  · exact ⟨0,LinearMap.ext fun x => Subsingleton.elim _ _⟩
  obtain ⟨y,hy⟩ := exists_ne (0 : X.V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k hy
  let f : (X ⊗ dual X) ⊗ X ⟶ X :=
    (α_ X (dual X) X).hom ≫ X ◁ (dualEvaluation X) ≫ (ρ_ X).hom
  refine ⟨φ (X.ρ a y),LinearMap.ext fun x => ?_⟩
  have e := f.comm a ((x ⊗ₜ[k] φ) ⊗ₜ[k] y)
  have w := h X y (x ⊗ₜ[k] φ)
  change f.hom.hom ((tensor (X ⊗ dual X) X).ρ a ((x ⊗ₜ[k] φ) ⊗ₜ[k] y)) = _ at e
  rw [w] at e
  change φ (X.ρ a y) • x = X.ρ a (φ y • x) at e
  rw [hφ,one_smul] at e
  exact e.symm

/-- On the endomorphism module the scalar action on the first leg can
slide past all endomorphisms. The antipode then contracts the two legs. -/
theorem trivial_of_scalar (ha : IsRightCoidealSubalgebra A)
    (s : ∀ a ∈ A, ∃ z : k, X.ρ a = z • 1) {a : H} (u : a ∈ A)
    (m : X.V ⊗[k] Module.Dual k X.V) :
    (tensor X (dual X)).ρ a m = counit (R := k) a • m := by
  let E := (TensorProduct.comm k X.V (Module.Dual k X.V)).trans (dualTensorHomEquiv k X.V X.V)
  obtain ⟨t,ht⟩ := ha a u
  have slide (v : A ⊗[k] H) :
      E (X.tensorAction (dual X) (TensorProduct.map A.val.toLinearMap LinearMap.id v) m) =
      E m * X.ρ (LinearMap.mul' k H ((antipode k).lTensor H
        (TensorProduct.map A.val.toLinearMap LinearMap.id v))) := by
    induction v with
    | add y z iy iz => simp only [map_add,LinearMap.add_apply,iy,iz,mul_add]
    | tmul b c =>
      obtain ⟨r,hr⟩ := s _ b.property
      rw [TensorProduct.map_tmul,tensorAction_tmul,LinearMap.lTensor_tmul,
        LinearMap.mul'_apply,map_mul]
      change E (TensorProduct.map (X.ρ b.val) ((dual X).ρ c) m) =
        E m * (X.ρ b.val * X.ρ (antipode k c))
      rw [hr]
      induction m with
      | add x y ix iy => simp only [map_add,ix,iy,add_mul]
      | tmul x φ =>
        rw [TensorProduct.map_tmul]
        apply LinearMap.ext
        intro y
        change φ (X.ρ (antipode k c) y) • (r • x) = φ (r • X.ρ (antipode k c) y) • x
        rw [map_smul,smul_eq_mul,smul_smul,mul_comm]
  have e := slide t
  rw [ht,mul_antipode_lTensor_comul_apply,X.ρ.commutes,Algebra.algebraMap_eq_smul_one,
    mul_smul_comm,mul_one] at e
  apply E.injective
  rw [map_smul]
  exact e

theorem le_iff_scalar (ha : IsRightCoidealSubalgebra A) :
    A ≤ rightCenter X ↔ ∀ a ∈ A, ∃ z : k, X.ρ a = z • 1 :=
  ⟨fun h _ u => scalar (h u),fun s =>
    (rightKernel.le_iff ha).mpr fun _ u => trivial_of_scalar ha s u⟩

theorem le_iff_character [Nontrivial X.V] (ha : IsRightCoidealSubalgebra A) :
    A ≤ rightCenter X ↔ ∃ χ : A →ₐ[k] k, ∀ a : A, X.ρ a.val = χ a • 1 := by
  rw [le_iff_scalar ha]
  constructor
  · intro s
    let f := X.ρ.comp A.val
    let g := f.codRestrict ⊥ (fun a => by
      obtain ⟨z,hz⟩ := s _ a.property
      exact Algebra.mem_bot.mpr ⟨z,by rw [Algebra.algebraMap_eq_smul_one]; exact hz.symm⟩)
    let e := Algebra.botEquiv k (Module.End k X.V)
    refine ⟨e.toAlgHom.comp g,fun a => ?_⟩
    rw [← Algebra.algebraMap_eq_smul_one]
    exact congrArg Subtype.val (e.symm_apply_apply (g a)).symm
  rintro ⟨χ,h⟩ a u
  exact ⟨_,h ⟨a,u⟩⟩

theorem le_bot_of_injective (inj : Function.Injective X.ρ) : rightCenter X ≤ ⊥ := by
  intro a h
  obtain ⟨z,hz⟩ := scalar h
  exact Algebra.mem_bot.mpr ⟨z,inj (by rw [X.ρ.commutes,Algebra.algebraMap_eq_smul_one,hz])⟩

end rightCenter
end CatLib.FiniteModuleRep
