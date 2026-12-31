/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:51:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.CuspPowers

/-! # Adic functions with values in a field extension

For an adic system the values of each polynomial expression in its
coefficients lie in a finite module. Krull intersection separates them
without choosing a valuation on the coefficient field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {G R K D : Type} [TopologicalSpace G] [CommRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [Fintype D] [DecidableEq D]
    {f g : G → K}

/-- The values lie in a finitely generated lattice, and they vary
continuously in its adic topology. -/
def Bounded (R : Type) [CommRing R] [IsLocalRing R] [Algebra R K] (f : G → K) : Prop :=
  ∃ M : Submodule R K, M.FG ∧ (∀ g, f g ∈ M) ∧
    ∀ (n : ℕ) x, ∀ᶠ y in 𝓝 x, f y - f x ∈ maximalIdeal R ^ n • M

namespace Bounded

theorem constant (R : Type) [CommRing R] [IsLocalRing R] [Algebra R K] (a : K) :
    Bounded R (fun _ : G => a) :=
  ⟨_,Submodule.fg_span_singleton a,fun _ => Submodule.mem_span_singleton_self a,
    fun _ _ => Eventually.of_forall fun _ => by simp⟩

theorem add (u : Bounded R f) (v : Bounded R g) : Bounded R (fun x => f x + g x) := by
  obtain ⟨M,hm,h,m⟩ := u
  obtain ⟨N,hn,k,l⟩ := v
  refine ⟨_,hm.sup hn,fun x => Submodule.add_mem_sup (h x) (k x),fun n x => ?_⟩
  filter_upwards [m n x,l n x] with y a b
  rw [add_sub_add_comm,Submodule.smul_sup]
  exact Submodule.add_mem_sup a b

omit [IsLocalRing R] in
theorem left {M N : Submodule R K} {I : Ideal R} {a b : K} (u : a ∈ I • M) (v : b ∈ N) :
    a * b ∈ I • (M * N) := by
  refine Submodule.smul_induction_on (p := fun x => x * b ∈ I • (M * N)) u ?_ ?_
  · intro r h z w
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul h (Submodule.mul_mem_mul w v)
  · intro x y h k
    rw [add_mul]
    exact Submodule.add_mem _ h k

theorem mul (u : Bounded R f) (v : Bounded R g) : Bounded R (fun x => f x * g x) := by
  obtain ⟨M,hm,h,m⟩ := u
  obtain ⟨N,hn,k,l⟩ := v
  refine ⟨_,hm.mul hn,fun x => Submodule.mul_mem_mul (h x) (k x),fun n x => ?_⟩
  filter_upwards [m n x,l n x] with y a b
  rw [show f y * g y - f x * g x = (f y - f x) * g y + (g y - g x) * f x by ring]
  exact Submodule.add_mem _ (left a (k y)) (mul_comm N M ▸ left b (h x))

theorem sum {ι : Type} (s : Finset ι) {v : ι → G → K} (u : ∀ i, Bounded R (v i)) :
    Bounded R (fun x => ∑ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (constant (G := G) R (0 : K))
  | @insert a s h ih => simpa [Finset.sum_insert h] using (u a).add ih

theorem prod {ι : Type} (s : Finset ι) {v : ι → G → K} (u : ∀ i, Bounded R (v i)) :
    Bounded R (fun x => ∏ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (constant (G := G) R (1 : K))
  | @insert a s h ih => simpa [Finset.prod_insert h] using (u a).mul ih

theorem closed [IsNoetherianRing R] (u : Bounded R f) (a : K) :
    IsClosed {x | f x = a} := by
  obtain ⟨M,c,_,m⟩ := u
  apply isClosed_iff_frequently.mpr
  intro x h
  have v (n : ℕ) : a - f x ∈ maximalIdeal R ^ n • M := by
    obtain ⟨y,e,l⟩ := (h.and_eventually (m n x)).exists
    rwa [← show f y = a from e]
  let z : M := ⟨a - f x,Submodule.smul_le_right (v 0)⟩
  have := Module.Finite.of_fg c
  have e : z ∈ ⨅ n : ℕ, maximalIdeal R ^ n • (⊤ : Submodule R M) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    have l := v n
    rw [← M.map_subtype_top,← Submodule.map_smul''] at l
    obtain ⟨b,t,q⟩ := l
    exact (show b = z from Subtype.ext q) ▸ t
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
    Submodule.mem_bot] at e
  exact (sub_eq_zero.mp (congrArg Subtype.val e : a - f x = (0 : K))).symm

end Bounded


theorem finite_of_dense {A B : Type} {f : G → B} {j : A → G}
    (h : DenseRange j) (c : ∀ b, IsClosed {x | f x = b}) (s : (range (f ∘ j)).Finite) :
    (range f).Finite := by
  apply s.subset
  refine range_subset_iff.mpr fun x => h.induction_on (p := fun x => f x ∈ range (f ∘ j))
    x ?_ (fun a => ⟨a,rfl⟩)
  convert s.isClosed_biUnion (f := fun b => {x | f x = b}) (fun b _ => c b) using 1
  ext
  simp [eq_comm]
end CatLib.Frobenius.Deformation
