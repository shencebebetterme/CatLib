/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:19:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.BasisEntries

/-! # Recovering a bialgebra equivalence from the coordinate equations -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.BialgebraTable
open Module Coalgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {R A B ι : Type*} [CommRing R] [Ring A] [Ring B] [Bialgebra R A] [Bialgebra R B]
  (b : Basis ι R A) (c : Basis ι R B)

variable [Fintype ι] [DecidableEq ι]

/-- Assemble a linear map from the images of basis vectors. -/
def ofEntries (u : ι → ι → R) : A →ₗ[R] B :=
  b.constr R fun i => ∑ j, u i j • c j

@[simp] theorem entries_ofEntries (u : ι → ι → R) :
    entries b c (ofEntries b c u) = u := by
  funext i j
  simp [entries, ofEntries, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem comp_eq_id (f : A →ₗ[R] B) (g : B →ₗ[R] A)
    (h : ∀ i j, ∑ a, entries b c f i a * entries c b g a j = if i = j then 1 else 0) :
    g ∘ₗ f = LinearMap.id := by
  apply b.ext
  intro i
  apply b.repr.injective
  refine Finsupp.ext fun j => ?_
  change b.repr (g (f (b i))) j = b.repr (b i) j
  rw [← apply_repr c b g]
  exact (h i j).trans (by simp [Finsupp.single_apply])

/-- These equations in the two specified bases are sufficient for all
the (co)algebra homomorphism laws on arbitrary vectors. -/
def equivOfEntries (f : A →ₗ[R] B) (g : B →ₗ[R] A)
    (h : IsIso (ofBasis b) (ofBasis c) (entries b c f) (entries c b g)) : A ≃ₐc[R] B := by
  let e : A ≃ₗ[R] B :=
    { f with
      invFun := g
      left_inv := fun x => LinearMap.congr_fun (comp_eq_id b c f g h.left) x
      right_inv := fun y => LinearMap.congr_fun (comp_eq_id c b g f h.right) y }
  have h₁ : f 1 = 1 := by
    apply c.repr.injective
    refine Finsupp.ext fun i => ?_
    rw [← apply_repr b c f]
    exact h.unit i
  have hm : (LinearMap.mul R A).compr₂ f = (LinearMap.mul R B).compl₁₂ f f := by
    refine b.ext fun i => b.ext fun j => ?_
    apply c.repr.injective
    refine Finsupp.ext fun l => ?_
    change c.repr (f (b i * b j)) l = c.repr (f (b i) * f (b j)) l
    rw [← apply_repr b c f, ← mul_repr c]
    exact h.mul i j l
  have he : (Coalgebra.counit (R := R)) ∘ₗ f = Coalgebra.counit := by
    refine b.ext fun i => ?_
    exact (counit_repr b c f i).symm.trans (h.counit i)
  have hd : TensorProduct.map f f ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ f := by
    refine b.ext fun i => ?_
    apply (c.tensorProduct c).repr.injective
    refine Finsupp.ext fun ⟨j,l⟩ => ?_
    exact (map_comul_repr b c f i j l).symm.trans
      ((h.comul i j l).symm.trans (comul_repr b c f i j l))
  let a := AlgEquiv.ofLinearEquiv e h₁ fun x y => LinearMap.congr_fun (LinearMap.congr_fun hm x) y
  exact BialgEquiv.ofAlgEquiv a (AlgHom.ext fun x => LinearMap.congr_fun he x)
    (AlgHom.ext fun x => LinearMap.congr_fun hd x)

theorem equivalent_iff : Equivalent (ofBasis b) (ofBasis c) ↔ Nonempty (A ≃ₐc[R] B) := by
  refine ⟨?_, fun ⟨e⟩ => equivalent_of_equiv b c e⟩
  rintro ⟨u,v,h⟩
  exact ⟨equivOfEntries b c (ofEntries b c u) (ofEntries c b v) (by simpa using h)⟩

end CatLib.ScalarDescent.BialgebraTable
