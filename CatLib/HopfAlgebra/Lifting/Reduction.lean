/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:15:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Separability

/-! # Reduction of free modules and their tensor powers

A basis over a discrete valuation ring and its reduction over the
residue field let us pass linear maps in either direction. Using
semilinear maps keeps all tensor products over the indicated rings.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {R k : Type*} [CommRing R] [Field k]

/-- The two properties of reduction modulo a uniformizer used below. -/
structure Residue (π : R →+* k) (t : R) : Prop where
  surjective : Function.Surjective π
  kernel : ∀ x, π x = 0 ↔ ∃ y, x = t * y

universe i

/-- A reduction map together with matching bases. -/
structure Reduction (π : R →+* k) (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module k N] where
  f : M →ₛₗ[π] N
  ι : Type i
  [fin : Fintype ι]
  b : Basis ι R M
  c : Basis ι k N
  red : ∀ i, f (b i) = c i

attribute [instance] Reduction.fin

namespace Reduction
variable {π : R →+* k} {t : R} {M N P Q : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module k Q]

/-- Reduction of the tensor product in the product basis. -/
def tensor (r : Reduction π M N) (s : Reduction π P Q) :
    Reduction π (M ⊗[R] P) (N ⊗[k] Q) where
  f := TensorProduct.map r.f s.f
  ι := r.ι × s.ι
  b := r.b.tensorProduct s.b
  c := r.c.tensorProduct s.c
  red ij := by
    obtain ⟨i,j⟩ := ij
    simp [Basis.tensorProduct_apply,r.red,s.red]

@[simp] theorem tensor_tmul (r : Reduction π M N) (s : Reduction π P Q) (m : M) (p : P) :
    (r.tensor s).f (m ⊗ₜ[R] p) = r.f m ⊗ₜ[k] s.f p := rfl

theorem surjective (r : Reduction π M N) (h : Residue π t) : Function.Surjective r.f := by
  intro y
  choose x hx using fun i => h.surjective (r.c.repr y i)
  refine ⟨∑ i, x i • r.b i, ?_⟩
  simp only [map_sum, map_smulₛₗ, hx, r.red, r.c.sum_repr]

theorem kernel (r : Reduction π M N) (h : Residue π t) (x : M) :
    r.f x = 0 ↔ ∃ y, x = t • y := by
  constructor
  · intro hx
    have hz (i : r.ι) : π (r.b.repr x i) = 0 := by
      have e := congrArg (r.c.coord i) ((congrArg r.f (r.b.sum_repr x)).trans hx)
      simp only [map_sum, map_smulₛₗ, r.red] at e
      classical
      simpa [Finsupp.single_apply] using e
    choose y hy using fun i => (h.kernel _).mp (hz i)
    refine ⟨∑ i, y i • r.b i, ?_⟩
    simpa only [hy, mul_smul, ← Finset.smul_sum] using (r.b.sum_repr x).symm
  · rintro ⟨y,rfl⟩
    rw [map_smulₛₗ, (h.kernel t).mpr ⟨1,(mul_one t).symm⟩,zero_smul]

theorem lift (r : Reduction π M N) (s : Reduction π P Q) (h : Residue π t) (v : N →ₗ[k] Q) :
    ∃ V : M →ₗ[R] P, ∀ x, s.f (V x) = v (r.f x) := by
  choose a ha using fun i => s.surjective h (v (r.c i))
  let V := r.b.constr R a
  have e : s.f.comp V = v.comp r.f := by
    apply r.b.ext
    intro i
    simp only [V, LinearMap.comp_apply, Basis.constr_basis, ha, r.red]
  exact ⟨V, LinearMap.congr_fun e⟩

theorem descend (r : Reduction π M N) (s : Reduction π P Q) (V : M →ₗ[R] P) :
    ∃ v : N →ₗ[k] Q, ∀ x, v (r.f x) = s.f (V x) := by
  let v := r.c.constr k (fun i => s.f (V (r.b i)))
  have e : v.comp r.f = s.f.comp V := by
    apply r.b.ext
    intro i
    simp only [v, LinearMap.comp_apply, r.red, Basis.constr_basis]
  exact ⟨v, LinearMap.congr_fun e⟩

theorem divide (r : Reduction π M N) (t : R) (f : M →ₗ[R] P)
    (div : ∀ x, ∃ y, f x = t • y) : ∃ g : M →ₗ[R] P, ∀ x, f x = t • g x := by
  choose a ha using fun i => div (r.b i)
  let g := r.b.constr R a
  have e : f = t • g := by
    apply r.b.ext
    intro i
    simp only [g, LinearMap.smul_apply, Basis.constr_basis, ha]
  exact ⟨g, LinearMap.congr_fun e⟩

/-- An algebra reduction also preserves products of tensors. -/
theorem tensor_mul {A B C D : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra k B]
    [Ring C] [Algebra R C] [Ring D] [Algebra k D] {r : Reduction π A B} {s : Reduction π C D}
    (hr : ∀ x y, r.f (x*y) = r.f x * r.f y) (hs : ∀ x y, s.f (x*y) = s.f x * s.f y)
    (x y : A ⊗[R] C) : (r.tensor s).f (x*y) = (r.tensor s).f x * (r.tensor s).f y := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp [add_mul,ha,hb]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add c d hc hd => simp [mul_add,hc,hd]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul,hr,hs]

end Reduction
end CatLib.HopfLifting
