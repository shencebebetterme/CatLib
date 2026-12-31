/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:34:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.CompleteModels

/-! # Nonconstancy of the original coordinates on every curve
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type} {R S : Type*} [CommRing R] [CommRing S]

open IsLocalRing

def Varying {B : Type} [CommRing B] [IsLocalRing B] (x : I → B) : Prop :=
  ∀ (K : Type) [Field K] (φ : B →+* K), RingHom.ker φ < maximalIdeal B →
    ∀ T : Subfield K, Finite T → ¬ ∀ i, φ (x i) ∈ T

def base (x : I → ℂ) (g : Poly I) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ (insert (atPoint x g)⁻¹ (range x))

def entries (x : I → ℂ) (g : Poly I) (i : I) : base x g :=
  ⟨x i,Algebra.subset_adjoin (mem_insert_of_mem _ (mem_range_self i))⟩

def inverse (x : I → ℂ) (g : Poly I) : base x g :=
  ⟨(atPoint x g)⁻¹,Algebra.subset_adjoin (mem_insert _ _)⟩

theorem eval_entries (x : I → ℂ) (g p : Poly I) :
    (atPoint (entries x g) p : ℂ) = atPoint x p :=
  map_at (base x g).val.toRingHom (entries x g) p

theorem inverse_mul {x : I → ℂ} {g : Poly I} (h : atPoint x g ≠ 0) :
    inverse x g * atPoint (entries x g) g = 1 := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul,eval_entries]
  exact inv_mul_cancel₀ h

theorem entries_induction {x : I → ℂ} {g : Poly I} {K : Type} [Field K]
    (f : base x g →+* K) (T : Subfield K)
    (u : f (inverse x g) ∈ T) (h : ∀ i, f (entries x g i) ∈ T) :
    ∀ a, f a ∈ T := by
  rintro ⟨a,ha⟩
  refine Algebra.adjoin_induction
    (p := fun b h => f ⟨b,h⟩ ∈ T) ?_ ?_ ?_ ?_ ha
  · intro b hb
    rcases hb with rfl | ⟨i,rfl⟩
    · exact u
    · exact h i
  · intro n
    change f (n : base x g) ∈ T
    rw [map_intCast]
    exact T.intCast_mem n
  · intro b c hb hc j k
    change f (⟨b,hb⟩ + ⟨c,hc⟩) ∈ T
    rw [map_add]
    exact T.add_mem j k
  · intro b c hb hc j k
    change f (⟨b,hb⟩ * ⟨c,hc⟩) ∈ T
    rw [map_mul]
    exact T.mul_mem j k

theorem at_mem {K : Type} [Field K] {z : I → K} {T : Subfield K}
    (h : ∀ i, z i ∈ T) (p : Poly I) : atPoint z p ∈ T :=
  (show T.subtype (atPoint (fun i => (⟨z i,h i⟩ : T)) p) = atPoint z p from
    map_at T.subtype _ _) ▸ (atPoint (fun i => (⟨z i,h i⟩ : T)) p).property


theorem closed_of_finite {A : Type} [CommRing A] {K : Type} [Field K]
    (f : A →+* K) (T : Subfield K) [Finite T] (h : ∀ a, f a ∈ T) :
    (RingHom.ker f).IsMaximal := by
  have u : f.range ≤ T.toSubring := by
    rintro _ ⟨a,rfl⟩
    exact h a
  have : Finite f.range := Finite.of_injective (fun a : f.range => (⟨_,u a.property⟩ : T))
    (fun a b hab => Subtype.ext (congrArg (Subtype.val : T → K) hab))
  have := Finite.of_injective _ (RingHom.quotientKerEquivRange f).injective
  have := RingHom.ker_isPrime f
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

theorem varying {B : Type} [CommRing B] [IsLocalRing B] {x : I → ℂ} {g : Poly I}
    (h : atPoint x g ≠ 0) (f : base x g →+* B) (m : Ideal (base x g))
    (e : m.map f = maximalIdeal B) : Varying (f ∘ entries x g) := by
  intro K _ φ t T hT u
  let ψ := φ.comp f
  have a : ψ (atPoint (entries x g) g) ∈ T := by
    rw [map_at]
    exact at_mem (z := ψ ∘ entries x g) u _
  have b : ψ (inverse x g) ∈ T := by
    have v := congrArg ψ (inverse_mul h)
    rw [map_mul,map_one] at v
    rw [eq_inv_of_mul_eq_one_left v]
    exact T.inv_mem a
  have v := closed_of_finite ψ T (entries_induction ψ T b u)
  have w : RingHom.ker ψ = Ideal.comap f (maximalIdeal B) :=
    v.eq_of_le (Ideal.comap_isPrime f _).ne_top (Ideal.comap_mono (f := f) t.le)
  apply t.not_ge
  rw [← e,Ideal.map_le_iff_le_comap]
  change m ≤ RingHom.ker ψ
  rw [w,← e]
  exact Ideal.le_comap_map
end CatLib.Frobenius.Deformation
