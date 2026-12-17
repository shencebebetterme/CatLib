/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:07:34 +08:00
-/
module

public import CatLib.LinearAlgebra.LagrangianSum

/-! # Lagrangians pulled back from symplectic reduction -/

@[expose] public section
namespace CatLib

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- For a reduction map `q : N⊥ → W` with kernel `N`, taking orthogonal
complements commutes with inverse image, viewed as a subspace of `V`.
In particular this applies to the quotient and form supplied by
`exists_symplectic_reduction`. -/
theorem orthogonal_reduction_lift (B : LinearMap.BilinForm k V) (N : Submodule k V)
    (D : LinearMap.BilinForm k W) (q : B.orthogonal N →ₗ[k] W)
    (onto : Function.Surjective q)
    (ker : (LinearMap.ker q).map (B.orthogonal N).subtype = N)
    (form : ∀ x y, D (q x) (q y) = B x y) (A : Submodule k W) :
    B.orthogonal ((A.comap q).map (B.orthogonal N).subtype) =
      ((D.orthogonal A).comap q).map (B.orthogonal N).subtype := by
  let S := B.orthogonal N
  have sub : N ≤ (A.comap q).map S.subtype := by
    apply le_trans ker.ge
    exact Submodule.map_mono (LinearMap.ker_le_comap q)
  ext v
  constructor
  · intro hv
    have hn : v ∈ S := fun u hu => hv u (sub hu)
    let x : S := ⟨v,hn⟩
    refine ⟨x,?_,rfl⟩
    change q x ∈ D.orthogonal A
    intro y hy
    obtain ⟨z,rfl⟩ := onto y
    rw [form]
    exact hv z ⟨z,hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    change q x ∈ D.orthogonal A at hx
    exact (form y x).symm.trans (hx _ hy)

/-- The inverse image of a Lagrangian in the reduced space is Lagrangian
in the original space, with no choice of complementary subspace. -/
theorem lagrangian_reduction_lift (B : LinearMap.BilinForm k V) (N : Submodule k V)
    (D : LinearMap.BilinForm k W) (q : B.orthogonal N →ₗ[k] W)
    (onto : Function.Surjective q)
    (ker : (LinearMap.ker q).map (B.orthogonal N).subtype = N)
    (form : ∀ x y, D (q x) (q y) = B x y) (A : Submodule k W) (h : D.orthogonal A = A) :
    B.orthogonal ((A.comap q).map (B.orthogonal N).subtype) =
      (A.comap q).map (B.orthogonal N).subtype := by
  rw [orthogonal_reduction_lift B N D q onto ker form, h]

end CatLib
