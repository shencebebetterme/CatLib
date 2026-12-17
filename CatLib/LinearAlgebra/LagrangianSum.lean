/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:57:26 +08:00
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! # Lagrangian subspaces in an orthogonal direct sum -/

@[expose] public section
namespace CatLib

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The orthogonal sum of the two forms pairs `(v,w)` with `(v',w')` by
`B v v' + C w w'`. -/
def sumPairing (B : LinearMap.BilinForm k V) (C : LinearMap.BilinForm k W) :
    LinearMap.BilinForm k (V × W) :=
  B.compl₁₂ (.fst k V W) (.fst k V W) + C.compl₁₂ (.snd k V W) (.snd k V W)

/-- The orthogonal complement of a product subspace is the product of the
orthogonal complements. Consequently direct sum preserves Lagrangians. -/
theorem orthogonal_product (B : LinearMap.BilinForm k V) (C : LinearMap.BilinForm k W)
    (S : Submodule k V) (T : Submodule k W) :
    (S.prod T).orthogonalBilin (sumPairing B C) = (S.orthogonalBilin B).prod (T.orthogonalBilin C) := by
  ext ⟨v,w⟩
  constructor
  · intro h
    constructor
    · intro x hx
      have eq := h (x,0) ⟨hx,T.zero_mem⟩
      simpa [sumPairing] using eq
    · intro y hy
      have eq := h (0,y) ⟨S.zero_mem,hy⟩
      simpa [sumPairing] using eq
  · rintro ⟨hv, hw⟩ ⟨x,y⟩ ⟨hx,hy⟩
    change B x v + C y w = 0
    rw [hv x hx, hw y hy, add_zero]

/-- For an isotropic subspace `N`, the alternating form induced on `N⊥/N`
is nondegenerate. Its value at two quotient classes is the original form
on any representatives in `N⊥`. -/
theorem exists_symplectic_reduction [FiniteDimensional k V] (B : LinearMap.BilinForm k V)
    (ha : LinearMap.IsAlt B) (hn : B.Nondegenerate) (N : Submodule k V)
    (hN : N ≤ B.orthogonal N) :
    let S := B.orthogonal N
    let R := N.comap S.subtype
    ∃ D : LinearMap.BilinForm k (S ⧸ R), LinearMap.IsAlt D ∧ D.Nondegenerate ∧
      R.map S.subtype = N ∧
      ∀ x y : S, D (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := by
  intro S R
  let A : LinearMap.BilinForm k S := B.compl₁₂ S.subtype S.subtype
  have left : R ≤ A.ker := by
    intro x hx
    ext y
    exact y.property x hx
  have right : R ≤ (LinearMap.flip A).ker := by
    intro x hx
    ext y
    exact ha.isRefl _ _ (y.property x hx)
  let D := A.liftQ₂ R R left right
  have alt : LinearMap.IsAlt D := by
    intro x
    induction x using Submodule.Quotient.induction_on with | _ x => exact ha x
  refine ⟨D, alt, alt.isRefl.nondegenerate_iff_separatingLeft.mpr ?_, ?_, fun _ _ ↦ rfl⟩
  swap
  · change (N.comap S.subtype).map S.subtype = N
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hN]
  intro x hx
  induction x using Submodule.Quotient.induction_on with | _ z =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (z : V) ∈ N
    rw [← B.orthogonal_orthogonal hn ha.isRefl N]
    intro v hv
    exact ha.isRefl _ _ (hx (Submodule.Quotient.mk ⟨v,hv⟩))

end CatLib
