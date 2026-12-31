/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:37:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ArithmeticSpread
public import CatLib.NumberTheory.ComplexFieldEmbedding
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-! # Generic points and equations for a locus of complex tuples
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 570000

variable {I : Type}

open Filter

/-- Specializations satisfying a principal open condition through the tuple. -/
def near (x : I → ℂ) : Filter (I → ℂ) where
  sets := {U | ∃ g : Poly I, atPoint x g ≠ 0 ∧
    ∀ y, Specializes x y → atPoint y g ≠ 0 → y ∈ U}
  univ_sets := ⟨1,by simp,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨p,h,t⟩ l
    exact ⟨p,h,fun y a b => l (t y a b)⟩
  inter_sets := by
    rintro _ _ ⟨p,h,t⟩ ⟨q,k,u⟩
    refine ⟨p*q,by rw [map_mul]; exact mul_ne_zero h k,?_⟩
    intro y a b
    rw [map_mul] at b
    exact ⟨t y a (left_ne_zero_of_mul b),u y a (right_ne_zero_of_mul b)⟩

theorem near_iff {x : I → ℂ} {P : (I → ℂ) → Prop} :
    (∀ᶠ y in near x, P y) ↔ ∃ g : Poly I, atPoint x g ≠ 0 ∧
      ∀ y, Specializes x y → atPoint y g ≠ 0 → P y := Iff.rfl

theorem near_specializes (x : I → ℂ) : ∀ᶠ y in near x, Specializes x y :=
  near_iff.mpr ⟨1,by simp,fun _ h _ => h⟩

theorem near_open {x : I → ℂ} {g : Poly I} (h : atPoint x g ≠ 0) :
    ∀ᶠ y in near x, atPoint y g ≠ 0 := near_iff.mpr ⟨g,h,fun _ _ v => v⟩

def Stable (P : (I → ℂ) → Prop) : Prop := ∀ x, ∀ᶠ y in near x, P y ↔ P x

theorem countable_domain (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] :
    ∃ f : R →+* ℂ, Injective f := by
  let K := FractionRing R
  have : Countable K := by
    apply (show Surjective (fun a : R × R => algebraMap R K a.1 / algebraMap R K a.2)
      from ?_).countable
    intro z
    obtain ⟨x,y,_,t⟩ := IsFractionRing.div_surjective R z
    exact ⟨(x,y),t⟩
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  obtain ⟨e⟩ := CatLib.exists_complex_ringHom_of_countable K
  exact ⟨e.comp (algebraMap R K),e.injective.comp (IsFractionRing.injective R K)⟩

theorem realize [Finite I] {x : I → ℂ} {p : Ideal (Poly I)} [p.IsPrime]
    (u : p ≤ RingHom.ker (atPoint x)) :
    ∃ y : I → ℂ, ∀ a, atPoint y a = 0 ↔ a ∈ p := by
  let A := Poly I ⧸ p
  have : Countable (Poly I) := inferInstance
  have : Countable A := (Ideal.Quotient.mk_surjective (I := p)).countable
  have : CharZero A := (Ideal.Quotient.lift p (atPoint x) (fun _ h => u h)).charZero
  obtain ⟨f,h⟩ := countable_domain A
  let g := f.comp (Ideal.Quotient.mk p)
  let y := g ∘ MvPolynomial.X
  have v : atPoint y = g := by
    ext i
    · simp
    · exact atPoint_X y i
  refine ⟨y,fun a => ?_⟩
  rw [v,RingHom.comp_apply,map_eq_zero_iff _ h,Ideal.Quotient.eq_zero_iff_mem]


/-- A single open condition isolates a component. Within it, all points
of the locus satisfy the full ideal of relations of its generic point. -/
theorem Stable.generic [Finite I] {P : (I → ℂ) → Prop} (h : Stable P) {w : I → ℂ}
    (hw : P w) :
    ∃ (x : I → ℂ) (g : Poly I), atPoint x g ≠ 0 ∧ P x ∧
      ∀ y, atPoint y g ≠ 0 → (P y ↔ Specializes x y) := by
  let A : Ideal (Poly I) := ⨅ y : {y // P y}, RingHom.ker (atPoint y.val)
  have m (p : Poly I) : p ∈ A ↔ ∀ y, P y → atPoint y p = 0 := by
    simp [A,RingHom.mem_ker]
  have z : A ≤ RingHom.ker (atPoint w) := fun p t => (m p).mp t w hw
  have := RingHom.ker_isPrime (atPoint w)
  obtain ⟨p,t,u⟩ := Ideal.exists_minimalPrimes_le z
  have := t.isPrime
  obtain ⟨x,e⟩ := realize u
  have col : A.colon {(1 : Poly I)} = A := by
    ext
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_one]
  obtain ⟨a,v⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes
    (N := A) (x := (1 : Poly I)) (I := p) (by rwa [col])
  have c (b : Poly I) : atPoint x b = 0 ↔ ∀ y, P y → atPoint y a ≠ 0 → atPoint y b = 0 := by
    rw [e,v,Submodule.mem_colon_singleton,smul_eq_mul,m]
    simp only [map_mul,mul_eq_zero]
    exact ⟨fun r y k j => (r y k).resolve_right j,
      fun r y k => or_iff_not_imp_right.mpr (r y k)⟩
  have a0 : atPoint x a ≠ 0 := by
    intro r
    exact zero_ne_one (((c 1).mpr fun y k j => (j ((c a).mp r y k j)).elim).symm.trans
      (map_one _))
  obtain ⟨b,b0,good⟩ := near_iff.mp (h x)
  have back (y) (k : P y) (j : atPoint y a ≠ 0) : Specializes x y :=
    fun q r => (c q).mp r y k j
  have px : P x := by
    by_contra r
    exact b0 ((c b).mpr fun y k j => by
      by_contra nb
      exact r ((good y (back y k j) nb).mp k))
  refine ⟨x,a*b,by rw [map_mul]; exact mul_ne_zero a0 b0,px,fun y hy => ?_⟩
  rw [map_mul] at hy
  exact ⟨fun k => back y k (left_ne_zero_of_mul hy),
    fun l => (good y l (right_ne_zero_of_mul hy)).mpr px⟩
end CatLib.Frobenius.Deformation
