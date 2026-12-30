/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:10:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ClusterBraids
public import CatLib.FusionCategory.Frobenius.IntervalGarside
public import CatLib.FusionCategory.Frobenius.CollisionTree
public import CatLib.FusionCategory.Frobenius.ColoredConfiguration

/-! # The disk words are exactly the round collisions

After forgetting the labels, the positive rotation of a separated
cluster gives a disk twist. Varying the connecting path gives every
disk twist. Inside a fixed color stabilizer there are only finitely
many conjugacy classes, so a common period can always be chosen.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius

open ArtinBraid BraidPadding PlaneConfiguration Disk Disk.Intervals ColoredBraid Sphere
variable {I : Type*} {n : ℕ}
namespace Motion

theorem standard_twist {k d : ℕ} (h : k+d < n) :
    braid (turn (block_separated n k d)) = twist (strand n) k (d+1) := by
  rw [twist_eq_square (strand_artin n) _ _ h]
  exact (artinLoops n).injective ((braid_origin _).trans (block_turn h))

theorem turn_twist {a : Ordered n} {A : Set (Fin n)} {c : ℂ}
    (ha : Separated a A c) : DiskTwist (braid (turn ha)) := by
  cases hd : A.ncard with
  | zero =>
    have : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp hd
    subst A
    rw [turn_empty]
    simpa only [twist] using interval_twist n 0 0 (by omega)
  | succ d =>
    obtain ⟨hn,g,h⟩ := turn_block ha hd
    rw [h]
    exact ((twist_eq_square (strand_artin n) 0 d (by omega)) ▸
      interval_twist n 0 (d+1) (by omega) : DiskTwist
        (Garside.halfTwist (fun j => strand n (0+j)) d ^ 2)).conjugate g

/-- The path to the local disk is allowed to permute the labels. -/
def Round (b : GroupOn n) : Prop :=
  ∃ (a : Ordered n) (A : Set (Fin n)) (c : ℂ) (h : Separated a A c) (g : GroupOn n),
    b = g * braid (turn h) * g⁻¹

theorem disk_iff_round (b : GroupOn n) : DiskTwist b ↔ Round b := by
  constructor
  · intro h
    obtain ⟨m,g,hm,hg⟩ := External.disk_collision h
    cases m with
    | zero =>
      have ha : Separated (origin n).val ∅ 0 := by simp [Separated]
      exact ⟨_,_,_,ha,g,by rw [turn_empty, hg,twist]⟩
    | succ d =>
      exact ⟨_,_,_,block_separated n (n-(d+1)) d,g,by rw [standard_twist (by omega),hg]⟩
  rintro ⟨a,A,c,h,g,rfl⟩
  exact (turn_twist h).conjugate g

end Motion
namespace External

/-- We need one packet of representatives per size and endpoint permutation.
Different permutations may give the same representative. -/
theorem finite_twist_classes (w : Fin n → I) :
    ∃ R : Set (stabilizer w), R.Finite ∧ R ⊆ twists (stabilizer w) ∧
      ∀ b ∈ twists (stabilizer w), ∃ x ∈ R, ∃ g : stabilizer w, b = g * x * g⁻¹ := by
  classical
  let P := (endpointPerm n).range
  choose f hf using fun p : P => p.property
  let J := Fin (n+1) × P
  let t (m : ℕ) := twist (strand n) (n-m) m
  have h (q : J) : DiskTwist (f q.2 * t q.1.val * (f q.2)⁻¹) :=
    (interval_twist _ _ _ (by have := q.1.isLt; omega)).conjugate _
  let x (q : J) := (TwistProduct.disk (h q)).colored w
  refine ⟨Set.range x,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact h q
  intro b hb
  obtain ⟨m,a,hm,ha⟩ := disk_collision hb
  let p : P := ⟨endpointPerm n a,⟨a,rfl⟩⟩
  have ep : endpointPerm n (a * (f p)⁻¹) = 1 := by
    rw [map_mul,map_inv,hf]
    exact mul_inv_cancel _
  let g : stabilizer w := ⟨a * (f p)⁻¹,show w ∘ endpointPerm n _ = w by rw [ep]; rfl⟩
  let q : J := (⟨m,by omega⟩,p)
  refine ⟨x q,⟨q,rfl⟩,g,Subtype.ext ?_⟩
  change b.val = a * (f p)⁻¹ * (f p * t m * (f p)⁻¹) * (a * (f p)⁻¹)⁻¹
  rw [show b.val = a * t m * a⁻¹ from ha]
  group

theorem uniform_twist_period (w : Fin n → I) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g) :
    ∃ r : ℕ, 0 < r ∧ ∀ g ∈ twists (stabilizer w), ρ (g^r) = 1 := by
  classical
  obtain ⟨R,hR,sub,covers⟩ := finite_twist_classes w
  have := hR.to_subtype
  let := Fintype.ofFinite R
  choose m hm e using fun x : R => p x.val (sub x.property)
  refine ⟨∏ x, m x,Finset.prod_pos (fun x _ => hm x),?_⟩
  intro b hb
  obtain ⟨x,hx,g,rfl⟩ := covers b hb
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (⟨x,hx⟩ : R))
  rw [hk,conj_pow,pow_mul,map_mul,map_mul,map_pow,
    show ρ (x ^ m ⟨x,hx⟩) = 1 from e _,one_pow,mul_one,← map_mul,mul_inv_cancel,map_one]

end External
end CatLib.Frobenius
