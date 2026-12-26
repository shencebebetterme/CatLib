/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The tensor product of modules over two algebras as a functor balanced over vector spaces.
-/
public import CatLib.CategoryTheory.Abelian.FiniteModules.TensorFunctor
public import CatLib.CategoryTheory.Abelian.FiniteModules.VectAction

@[expose] public section
/-! # The tensor product of modules is balanced over vector spaces -/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace CatLib.FiniteModules


section PureTensors

/-- If every element of `P` is a sum of elements of `S` and every element of `Q` is a sum of
elements of `T`, then every element of `P ⊗ Q` is a sum of pure tensors `p ⊗ q` with `p` in
`S` and `q` in `T`. -/
theorem closure_image2_tmul (k : Type*) [CommSemiring k] {P Q : Type*} [AddCommMonoid P]
    [Module k P] [AddCommMonoid Q] [Module k Q] {S : Set P} {T : Set Q}
    (hS : AddSubmonoid.closure S = ⊤) (hT : AddSubmonoid.closure T = ⊤) :
    AddSubmonoid.closure (Set.image2 (fun p q => p ⊗ₜ[k] q) S T) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have hx : x ∈ AddSubmonoid.closure S := hS ▸ AddSubmonoid.mem_top x
    have hy : y ∈ AddSubmonoid.closure T := hT ▸ AddSubmonoid.mem_top y
    induction hx using AddSubmonoid.closure_induction with
    | mem p hp =>
      induction hy using AddSubmonoid.closure_induction with
      | mem q hq => exact AddSubmonoid.subset_closure ⟨p, hp, q, hq, rfl⟩
      | zero =>
        rw [TensorProduct.tmul_zero]
        exact zero_mem _
      | add q q' _ _ hq hq' =>
        rw [TensorProduct.tmul_add]
        exact add_mem hq hq'
    | zero =>
      rw [TensorProduct.zero_tmul]
      exact zero_mem _
    | add p p' _ _ hp hp' =>
      rw [TensorProduct.add_tmul]
      exact add_mem hp hp'
  | add z z' hz hz' => exact add_mem hz hz'

/-- Two morphisms of finitely generated modules agree when they agree on a set of elements
whose sums exhaust the source. -/
theorem hom_ext_of_closure {R : Type*} [Ring R] {X Y : FGModuleCat.{w} R} {φ ψ : X ⟶ Y}
    {S : Set X} (hS : AddSubmonoid.closure S = ⊤)
    (h : ∀ s ∈ S, φ.hom.hom s = ψ.hom.hom s) : φ = ψ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.toAddMonoidHom_injective
  exact AddMonoidHom.eq_of_eqOn_denseM hS h

end PureTensors

end CatLib.FiniteModules
