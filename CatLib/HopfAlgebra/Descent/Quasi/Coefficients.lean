/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:47:29 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.RestrictData

/-! # Finite type subalgebras carrying the entire model -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Filter
variable {k H ι : Type*} [Field k] [Ring H] [Algebra k H]
variable (F : Type*) [Field F] [Algebra F k] [Finite ι]

abbrev coeff (F : Type*) [Field F] [Algebra F k] (s : Finset k) :=
  Algebra.adjoin F (s : Set k)

theorem scalar (x : k) : ∀ᶠ s : Finset k in atTop, x ∈ Set.range (algebraMap (coeff F s) k) := by
  filter_upwards [eventually_ge_atTop ({x} : Finset k)] with s h
  exact ⟨⟨x,Algebra.subset_adjoin (h (Finset.mem_singleton_self x))⟩,rfl⟩

theorem coordinates {V : Type*} [AddCommGroup V] [Module k V]
    (b : Basis ι k V) (x : V) : ∀ᶠ s : Finset k in atTop, x ∈ Submodule.span (coeff F s) (Set.range b) := by
  filter_upwards [eventually_all.mpr fun i => scalar F (b.repr x i)] with s h
  exact (b.mem_span_iff_repr_mem (coeff F s) x).mpr h

theorem closed (b : Basis ι k H) : ∀ᶠ s : Finset k in atTop, Closed (coeff F s) b := by
  filter_upwards [coordinates F b 1,eventually_all.mpr fun i => eventually_all.mpr
    fun j => coordinates F b (b i * b j)] with _ u m
  exact ⟨u,m⟩

theorem fits (b : Basis ι k H) (D : Data k H) :
    ∀ᶠ s : Finset k in atTop, Fits (coeff F s) b D := by
  let b₂ := b.tensorProduct b
  let b₃ := b.tensorProduct b₂
  filter_upwards [eventually_all.mpr fun i => coordinates F b₂ (D.delta (b i)),
    eventually_all.mpr fun i => scalar F (D.counit (b i)),
    coordinates F b₃ D.phi,coordinates F b₃ D.invPhi,
    eventually_all.mpr fun i => coordinates F b (D.antipode (b i)),
    eventually_all.mpr fun i => coordinates F b (D.inverse (b i)),
    coordinates F b D.alpha,coordinates F b D.beta,coordinates F b D.integral]
    with _ v w x y a c e f g
  exact ⟨v,w,x,y,a,c,e,f,g⟩

theorem quotient {n : ℕ} (b : Basis ι k H) (s : MatrixQuotient k H n) :
    ∀ᶠ t : Finset k in atTop, ∀ c : Closed (coeff F t) b, MatrixQuotient (coeff F t) c.algebra n := by
  obtain ⟨q,h⟩ := s
  choose x e using fun i j : Fin n => h (Matrix.single i j 1)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => coordinates F b (x i j),
    eventually_all.mpr fun l => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => scalar F (q (b l) i j)] with t p a
  intro c
  exact quotient_of_span c.algebra (b := b) (fun _ => Iff.rfl) q a
    fun i j => ⟨_,p i j,e i j⟩

end CatLib.ScalarDescent.Quasi
