/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:00:13 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.Transparent
public import CatLib.FusionCategory.PrimeDegrees.SupportReduction

/-! # Two primes and a square-free factor in the global dimension -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C] {p : ℕ}
open FusionCenter

attribute [local instance] subBraided
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem solvable_of_support_no_tannakian {q a b n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (nd : IsMugerNondegenerate C) (size : fusionGlobalFPDim (C := C) k = n)
    (sup : Supported k C (p^a*q^b))
    (no : ¬ HasNontrivialTannakianSubcategory k C) : IsSolvableFusion k C := by
  let := SimpleClass.fintype k C
  let T := (invertibles k C).centralizer
  have h : IsWeaklyIntegralFusion (C := C) k := ⟨n,by rw [size,Int.cast_natCast]⟩
  have eq : T.property = adjointSubcategory (⊤ : ObjectProperty C) := by
    unfold T
    rw [centralizer,centralizerClasses_property,invertibles_property,
      (adjoint_pointed_centralizers (k := k) nd).2]
  have int : IsIntegralFusion (C := T.Category) k := by
    intro Y
    rw [T.fpDim_obj]
    exact (integralClasses_iff k _).mp (h.adjoint_le_integral k _ (eq ▸ Y.property))
  have pt := pointed_of_support int
    ((invertibles k C).transparent_invertibles_in_centralizer le_rfl)
    (fun t => no (t.map { F := T.property.ι, ff := T.property.fullyFaithfulι }))
    hp hq (sup.of_embedding T.property.ι T.property.fullyFaithfulι)
  have nil := T.nilpotent_of_adjoint_le (nilpotent_of_pointed (k := k) pt) eq.ge
  have tower := ClosedSimpleClasses.cyclic_tower nil (⊤ : ClosedSimpleClasses k C)
  rw [property_top] at tower
  exact solvable_of_cyclicallyNilpotent tower

theorem solvable_of_support {q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (X : Witt.Model k) {n : ℕ} (size : fusionGlobalFPDim (C := X.C) k = n)
    (sup : Supported k X.C (p^a*q^b)) : IsSolvableFusion k X.C := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    let := SimpleClass.fintype k X.C
    by_cases tan : HasNontrivialTannakianSubcategory k X.C
    · obtain ⟨D,c,s,t,gt,⟨i⟩⟩ := tan
      let := SimpleClass.fintype k D
      let T := FusionImage.classes k i.F i.ff
      have dim : 1 < T.fpDim := gt.trans_eq (FusionImage.fpDim k i.F i.ff).symm
      obtain ⟨G,g,f,j,eq⟩ := Deequivariantization.present (tannakian_image i t)
      change image j = T at eq
      rw [← eq,image_dim] at dim
      obtain ⟨m,d,e⟩ := reduction_order (X := X) j size
      have gtG : 1 < Nat.card G := by exact_mod_cast dim
      have pos : 1 ≤ m := by
        have h := one_le_fusionGlobalFPDim k (reduce (X := X) j).C
        rw [d] at h
        exact_mod_cast h
      have lt : m < n := by
        rw [e]
        exact lt_mul_of_one_lt_left pos (one_lt_pow₀ gtG (by decide))
      obtain ⟨sol,rest⟩ := support_reduction (X := X) j hp hq
        ⟨n,by rw [size,Int.cast_natCast]⟩ sup
      exact lift_solvable (X := X) j (ih m lt _ d rest)
    · exact solvable_of_support_no_tannakian hp hq X.nd size sup tan

/-- Natale, Proposition 5.3. The two exponents may depend on the
integral simple. Only weak integrality of the whole category is needed. -/
theorem solvable_of_two_prime_degrees {q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (nd : IsMugerNondegenerate C) (w : IsWeaklyIntegralFusion (C := C) k)
    (degrees : ∀ i : SimpleClass C, ∀ d : ℕ, fusionFPDim k i.rep = d →
      ∃ a b : ℕ, d = p^a*q^b) : IsSolvableFusion k C := by
  let := SimpleClass.fintype k C
  obtain ⟨z,hz⟩ := w
  have pos : 0 ≤ z := by
    have h := zero_le_one.trans (one_le_fusionGlobalFPDim k C)
    rw [hz] at h
    exact_mod_cast h
  have size : fusionGlobalFPDim (C := C) k = z.toNat := by
    rw [hz,← Int.cast_natCast z.toNat,Int.toNat_of_nonneg pos]
  have aux (i : SimpleClass C) : ∃ a b : ℕ, ∀ d : ℕ, fusionFPDim k i.rep = d → d = p^a*q^b := by
    by_cases h : ∃ d : ℕ, fusionFPDim k i.rep = d
    · obtain ⟨d,hd⟩ := h
      obtain ⟨a,b,rfl⟩ := degrees i d hd
      exact ⟨a,b,fun t ht => Nat.cast_injective (R := ℝ) (ht.symm.trans hd)⟩
    exact ⟨0,0,fun t ht => (h ⟨t,ht⟩).elim⟩
  choose a b eq using aux
  apply solvable_of_support (a := Finset.univ.sup a) (b := Finset.univ.sup b) hp hq
    (Witt.ofCategory k C nd) size
  intro i d h
  rw [eq i d h]
  exact mul_dvd_mul (pow_dvd_pow _ (Finset.le_sup (f := a) (Finset.mem_univ i)))
    (pow_dvd_pow _ (Finset.le_sup (f := b) (Finset.mem_univ i)))

theorem supported_of_square_bound {b n : ℕ}
    (nd : IsMugerNondegenerate C) (size : fusionGlobalFPDim (C := C) k = n)
    (bound : ∀ m : ℕ, m ^ 2 ∣ n → m ∣ b) : Supported k C b := by
  intro i d h
  exact bound _ (square_dvd nd size i (by rw [h,Nat.cast_pow]))

theorem solvable_of_no_tannakian {q a b n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (nd : IsMugerNondegenerate C) (size : fusionGlobalFPDim (C := C) k = n)
    (bound : ∀ m : ℕ, m ^ 2 ∣ n → m ∣ p^a*q^b)
    (no : ¬ HasNontrivialTannakianSubcategory k C) : IsSolvableFusion k C := by
  exact solvable_of_support_no_tannakian hp hq nd size (supported_of_square_bound nd size bound) no

theorem solvable_of_square_bound {q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (X : Witt.Model k) {n : ℕ} (size : fusionGlobalFPDim (C := X.C) k = n)
    (bound : ∀ m : ℕ, m ^ 2 ∣ n → m ∣ p^a*q^b) : IsSolvableFusion k X.C := by
  exact solvable_of_support hp hq X size (supported_of_square_bound X.nd size bound)

/-- Natale, 2017, Corollary 5.4. The squarefree factor may share primes
with the two powers and the two primes may coincide. -/
theorem solvable_of_two_prime_squarefree {q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (sq : Squarefree c) (nd : IsMugerNondegenerate C)
    (size : fusionGlobalFPDim (C := C) k = (p^a*q^b*c : ℕ)) : IsSolvableFusion k C :=
  solvable_of_square_bound (a := a) (b := b) hp hq (Witt.ofCategory k C nd) size
    (fun _ d => sq.dvd_of_squarefree_of_mul_dvd_mul_left (by rwa [← pow_two]))

/-- Natale, 2013, Theorem 7.4. -/
theorem weak_of_two_prime_squarefree {q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (sq : Squarefree c) (nd : IsMugerNondegenerate C)
    (size : fusionGlobalFPDim (C := C) k = (p^a*q^b*c : ℕ)) :
    IsWeaklyGroupTheoreticalFusion k C :=
  weaklyGroupTheoretical_of_solvable k (solvable_of_two_prime_squarefree hp hq sq nd size)

end CatLib.PrimeDegrees
