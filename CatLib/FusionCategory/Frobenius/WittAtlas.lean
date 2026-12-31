/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:22:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftedActions

/-! # Lifting the constant field and deck transformations to Witt vectors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Witt

open WittVector

variable {p : ℕ} [Fact p.Prime] {k K G I : Type} [Field k] [Field K] [Group G]
    [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] [Algebra k K]
    {φ : G →* RingAut K}

abbrev W (p : ℕ) [Fact p.Prime] (k : Type) [Field k] := WittVector p k

def lift (p : ℕ) [Fact p.Prime] (φ : G →* RingAut K) : G →* RingAut (W p K) where
  toFun g :=
    { WittVector.map (φ g).toRingHom with
      invFun := WittVector.map (φ g).symm.toRingHom
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
  map_one' := RingEquiv.ext fun x => by
    change WittVector.map (φ 1).toRingHom x = x
    ext; simp
  map_mul' g h := RingEquiv.ext fun x => by
    change WittVector.map (φ (g*h)).toRingHom x =
      WittVector.map (φ g).toRingHom (WittVector.map (φ h).toRingHom x)
    ext; simp [map_mul]

omit [CharP K p] [PerfectRing K p] in
theorem coeff (φ : G →* RingAut K) (g : G) (x : W p K) (n : ℕ) :
    (lift p φ g x).coeff n = φ g (x.coeff n) := rfl

omit [CharP K p] [PerfectRing K p] in
theorem residue (φ : G →* RingAut K) (g : G) (x : W p K) :
    constantCoeff (lift p φ g x) = φ g (constantCoeff x) := rfl

def embed (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] :
    W p k →+* W p K := WittVector.map (algebraMap k K)

omit [CharP K p] [PerfectRing K p] [CharP k p] [PerfectRing k p] in
theorem fixed (h : ∀ a, algebraMap k K a ∈ invariants φ) (b : W p k) :
    embed p k K b ∈ invariants (lift p φ) := by
  intro g
  ext n
  exact h (b.coeff n) g

theorem split (x : W p k) : ∃ a c, x = a^p + (p:W p k)*c := by
  obtain ⟨y,e⟩ := (frobeniusEquiv k p).surjective (constantCoeff x)
  obtain ⟨a,ha⟩ := (witt (p := p) (K := k)).onto y
  have h : constantCoeff (x - a^p) = 0 := by rw [map_sub,map_pow,ha,sub_eq_zero]; exact e.symm
  obtain ⟨c,hc⟩ := (witt.ker _).mp h
  exact ⟨a,c,by rw [← hc,add_sub_cancel]⟩

variable {f : I → (W p K)ˣ} {U : I → Subring K} {V : I → I → Subring K}

omit [PerfectRing K p] in
theorem base (A : Atlas p constantCoeff f U V) (C : Cover k (weights constantCoeff f) U V)
    (constants : ∀ a, algebraMap k K a ∈ invariants φ)
    (weight : ∀ i, (f i).val ∈ invariants (lift p φ))
    (desc : ∀ a ∈ invariants φ, ∀ i, a ∈ U i → a ∈ affine k (weights constantCoeff f) i) :
    FixedBase k A (embed p k K) (invariants (lift p φ)) := by
  let _ : CharZero (W p K) := witt_zero
  refine ⟨?_,?_,fixed constants,weight,fun i => inv_unit _ (weight i),
    inv_sat _ _,fun x h i m => desc _ (fun g => congrArg constantCoeff (h g)) i m⟩
  · intro c
    obtain ⟨b,eq⟩ := (witt (p := p) (K := k)).onto c
    exact ⟨b,congrArg (algebraMap k K) eq⟩
  intro b i
  rw [scale,pow_zero,one_mul]
  exact (A.chart i).constants _ (fun b => C.base i
    ((affine k (weights constantCoeff f) i).algebraMap_mem (constantCoeff b))) split b

variable {J : Type} [Fintype J] {Z : I → J → (W p K)ˣ}

omit [PerfectRing K p] in
theorem tame {m : ℕ} (F : Frames p constantCoeff f U V Z) (t : (m:K) ≠ 0)
    (st : ∀ i, Stable φ (U i)) (weight : ∀ i, (f i).val ∈ invariants (lift p φ))
    (root : ∀ i j, (Z i j).val ^ m ∈ invariants (lift p φ))
    (roots : ∀ i a, a^m = 1 → a ∈ U i) :
    Symmetries m F (lift p φ) φ :=
  ⟨t,residue φ,st,weight,root,roots⟩

end Witt

end CatLib.Frobenius.External.Companion.Specialization
