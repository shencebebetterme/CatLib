/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:52:17 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.GenericSplitting

/-! # Synchronizing interpolations at different lengths

The return times are allowed to differ. After taking a common multiple
all samples have the same time index and the same four-point substitution.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Sphere Hodge External
variable {ℓ r : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ι : Type*} [Finite ι] {n : ι → ℕ} {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    {A : ∀ i, Representation ℂ (Ordered r (n i)) (V i)}


omit [∀ i, FiniteDimensional ℂ (V i)] in
theorem common_place (h : ∀ i, Interpolable (A i)) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ), ∀ i, InterpolableAt κ (A i) := by
  choose S m t using h
  obtain ⟨ℓ,e,κ,l⟩ := BoundedPlace.finite _ (Set.finite_iUnion m)
  exact ⟨ℓ,e,κ,fun i => t i ℓ κ fun x u => l x (Set.mem_iUnion.mpr ⟨i,u⟩)⟩

omit [∀ i, FiniteDimensional ℂ (V i)] in
theorem common_action (w : UniformOrdered r) (hn : ∀ i, 0 < n i)
    (h : ∀ i, InterpolableAt κ (A i)) :
    ∃ (f : FreePair) (δ : GroupOf r 4 →ₜ* GroupOf r 4) (p k : ℕ),
      Move.Aligned f δ ∧ ∀ i, ∃ (D : Pencil.Chart Growth.first (GroupOf r (n i)))
        (σ : GroupOf r (n i) →ₜ* GroupOf r (n i))
        (R : Representation ℂ (GroupOf r (n i)) (V i)),
        Testing κ p r (n i) D f σ ∧ PlaceContinuous κ.toRingHom R ∧ discrete R = A i ∧
          Nonempty (Interpolation κ σ R k) := by
  choose R c eq b v using h
  obtain ⟨d,test⟩ := w
  let D i := d (n i) (hn i)
  have av : ∀ᶠ p : ℕ in atTop, ∀ i, p.Prime → (D i).GoodPrime p ∧ b i ≤ p := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (b i),
      eventually_gt_atTop (Nat.card (Equiv.Perm (D i).Sheets))] with p bp cp
    exact fun y => ⟨⟨y,cp⟩,bp⟩
  obtain ⟨N,bound⟩ := eventually_atTop.mp av
  obtain ⟨p,hp,q⟩ := Nat.exists_infinite_primes (max N (ℓ+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (eventually_all.mpr v)
  obtain ⟨f,y,t⟩ := test ℓ κ p q (by omega) W op one
  obtain ⟨γ,z⟩ := t 4 (by decide)
  obtain ⟨δ,a⟩ := Move.aligned z
  choose σ u using fun i => t (n i) (hn i)
  choose k pos e using fun i =>
    sub y i p (D i) (σ i) (u i) (bound p (by omega) i q).1 (by omega) (bound p (by omega) i q).2
  let := Fintype.ofFinite ι
  let m := ∏ i, k i
  have hm : 0 < m := Finset.prod_pos fun i _ => pos i
  refine ⟨f,δ,p,m,a,fun i => ⟨D i,σ i,R i,u i,c i,eq i,?_⟩⟩
  obtain ⟨j,l⟩ : k i ∣ m := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
  rw [l] at hm ⊢
  exact e i j (Nat.pos_of_mul_pos_left hm)

end CatLib.Frobenius.Growth.Torus
