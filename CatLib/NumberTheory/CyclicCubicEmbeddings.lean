/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:25:13 +08:00
-/
module

public import CatLib.NumberTheory.CyclicCubicOrder
public import CatLib.NumberTheory.ComplexEmbeddings
public import CatLib.NumberTheory.FixedIntegers

/-! # The three real embeddings of a cubic Galois field -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicCubic
open scoped Classical
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

/-- A real cubic field and a lift of a generator of its Galois group. -/
structure Frame (K : IntermediateField ℚ ℂ) where
  σ : G
  real : ∀ z ∈ K, (z.re : ℂ) = z
  e : Fin 3 ≃ (K ≃ₐ[ℚ] K)
  lift : ∀ i : Fin 3, ∀ z : K, (σ ^ i.val) (z : ℂ) = e i z

namespace Frame

variable {K : IntermediateField ℚ ℂ}

theorem exists_frame [IsGalois ℚ K] (deg : Module.finrank ℚ K = 3)
    (real : ∀ z ∈ K, (z.re : ℂ) = z) : Nonempty (Frame K) := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank ℚ K by omega)
  let Γ := K ≃ₐ[ℚ] K
  let := Fintype.ofFinite Γ
  have card : Fintype.card Γ = 3 := by
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank,deg]
  let : Nontrivial Γ := Fintype.one_lt_card_iff_nontrivial.mp (by rw [card]; decide)
  obtain ⟨g,hg⟩ := exists_ne (1 : Γ)
  have cube : g^3 = 1 := by rw [← card]; exact pow_card_eq_one
  have h₂ : g^2 ≠ 1 := by
    intro h
    rw [show 3 = 2+1 from rfl,pow_succ,h,one_mul] at cube
    exact hg cube
  have h₃ : g^2 ≠ g := fun eq => hg (mul_left_cancel (a := g) (b := g) (c := 1) (by simpa only [sq,mul_one] using eq))
  have inj : Function.Injective (fun i : Fin 3 => g ^ i.val) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hg,hg.symm,h₂,h₂.symm,h₃,h₃.symm]
  let e : Fin 3 ≃ Γ := Equiv.ofBijective (fun i : Fin 3 => g ^ i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,(Fintype.card_fin _).trans card.symm⟩)
  obtain ⟨σ,hσ⟩ := extend_complex_embedding K (K.val.comp g.toAlgHom)
  have ext (x : K) : σ (x : ℂ) = g x := hσ x
  refine ⟨σ,real,e,fun i z => ?_⟩
  change (σ^i.val) (z : ℂ) = ((g^i.val) z : ℂ)
  fin_cases i <;> simp [sq,AlgEquiv.mul_apply,ext] <;> rfl

variable (F : Frame K)

/-- The chosen real orbit in cyclic order. -/
def vector (z : ℂ) : Triple := fun i => ((F.σ ^ i.val) z).re

@[simp] theorem vector_zero (z : ℂ) : F.vector z 0 = z.re := by simp [vector]
@[simp] theorem vector_one (z : ℂ) : F.vector z 1 = (F.σ z).re := by simp [vector]
@[simp] theorem vector_two (z : ℂ) : F.vector z 2 = (F.σ (F.σ z)).re := by
  simp [vector,sq,AlgEquiv.mul_apply]

theorem powers (i : Fin 3) : F.e i = F.e 1 ^ i.val := by
  ext z
  have u (x : K) : F.σ (x : ℂ) = F.e 1 x := by simpa using F.lift 1 x
  rw [← F.lift]
  fin_cases i <;> simp [sq,AlgEquiv.mul_apply,u]

include F in
theorem cube (g : K ≃ₐ[ℚ] K) : g^3 = 1 := by
  let := Fintype.ofEquiv _ F.e
  have card := (Fintype.card_congr F.e.symm).trans (Fintype.card_fin 3)
  rw [← card]
  exact pow_card_eq_one

theorem e_zero : F.e 0 = 1 := by rw [F.powers]; simp

theorem e_add (i j : Fin 3) : F.e (i+j) = F.e i * F.e j := by
  rw [F.powers (i+j),Fin.val_add,← pow_eq_pow_mod _ (F.cube _),pow_add,← F.powers,← F.powers]

theorem third {z : ℂ} (hz : z ∈ K) : F.σ (F.σ (F.σ z)) = z := by
  have cube := F.cube (F.e 1)
  have u (x : K) : F.σ (x : ℂ) = F.e 1 x := by simpa using F.lift 1 x
  let x : K := ⟨z,hz⟩
  change F.σ (F.σ (F.σ (x : ℂ))) = (x : ℂ)
  rw [u,u,u]
  exact congrArg (fun g : K ≃ₐ[ℚ] K => (g x : ℂ)) cube

theorem moves {z : ℂ} (hz : z ∈ K) : F.σ z ∈ K := by
  let x : K := ⟨z,hz⟩
  have u : F.σ z = F.e 1 x := by simpa [x] using F.lift 1 x
  exact u.symm ▸ (F.e 1 x).property

theorem ofReal {z : ℂ} (hz : z ∈ K) (i : Fin 3) :
    (F.vector z i : ℂ) = (F.σ ^ i.val) z := by
  apply F.real
  rw [show (F.σ ^ i.val) z = F.e i ⟨z,hz⟩ from F.lift i ⟨z,hz⟩]
  exact Subtype.property _

theorem turn_vector {z : ℂ} (hz : z ∈ K) :
    turn (F.vector z) = F.vector (F.σ z) := by
  funext i
  fin_cases i <;> simp [turn,F.third hz]

theorem orbit [IsGalois ℚ K] (τ : G) :
    ∃ i : Fin 3, ∀ z ∈ K, τ z = (F.σ^i.val) z := by
  obtain ⟨i,h⟩ := F.e.surjective (τ.restrictNormal K)
  exact ⟨i,fun z hz => (AlgEquiv.restrictNormal_apply K τ ⟨z,hz⟩).symm.trans
    ((congrArg (fun g : K ≃ₐ[ℚ] K => (g ⟨z,hz⟩ : ℂ)) h.symm).trans (F.lift i ⟨z,hz⟩).symm)⟩

theorem fixed_int [IsGalois ℚ K] {z : ℂ} (hz : z ∈ K) (a : IsIntegral ℤ z)
    (h : F.σ z = z) : ∃ n : ℤ, (n : ℂ) = z := by
  apply integer_of_fixed_complex a
  intro τ
  obtain ⟨i,w⟩ := F.orbit τ
  rw [w z hz]
  fin_cases i <;> simp [sq,AlgEquiv.mul_apply,h]

theorem vector_mul {z w : ℂ} (hz : z ∈ K) (hw : w ∈ K) :
    F.vector (z*w) = F.vector z * F.vector w := by
  funext i
  apply Complex.ofReal_injective
  rw [F.ofReal (K.mul_mem hz hw),Pi.mul_apply,Complex.ofReal_mul,F.ofReal hz,F.ofReal hw,map_mul]

theorem vector_div {z w : ℂ} (hz : z ∈ K) (hw : w ∈ K) :
    F.vector (z/w) = F.vector z / F.vector w := by
  funext i
  apply Complex.ofReal_injective
  rw [F.ofReal (K.div_mem hz hw),Pi.div_apply,Complex.ofReal_div,F.ofReal hz,F.ofReal hw,map_div₀]

/-- The vector of conjugates of an integer of the given field. -/
def integers : Subring Triple where
  carrier := {x | ∃ z ∈ K, IsIntegral ℤ z ∧ x = F.vector z}
  zero_mem' := ⟨0,K.zero_mem,isIntegral_zero,by ext i; simp [vector]⟩
  one_mem' := ⟨1,K.one_mem,isIntegral_one,by ext i; simp [vector]⟩
  add_mem' := by
    rintro _ _ ⟨z,hz,a,rfl⟩ ⟨w,hw,b,rfl⟩
    exact ⟨z+w,K.add_mem hz hw,a.add b,by ext i; simp [vector]⟩
  mul_mem' := by
    rintro _ _ ⟨z,hz,a,rfl⟩ ⟨w,hw,b,rfl⟩
    exact ⟨z*w,K.mul_mem hz hw,a.mul b,(F.vector_mul hz hw).symm⟩
  neg_mem' := by
    rintro _ ⟨z,hz,a,rfl⟩
    exact ⟨-z,K.neg_mem hz,a.neg,by ext i; simp [vector]⟩

/-- The ring of integers as a cyclic cubic order in real coordinates. -/
def order [IsGalois ℚ K] : Order := Order.ofSubring F.integers (by
    rintro _ ⟨z,hz,a,rfl⟩
    exact ⟨F.σ z,F.moves hz,a.map (F.σ.toAlgHom.restrictScalars ℤ),F.turn_vector hz⟩) (by
    rintro _ ⟨z,hz,a,rfl⟩ eq
    have h : F.σ z = z := by
      have b : z.re = (F.σ z).re := by simpa using eq
      exact (F.real _ (F.moves hz)).symm.trans ((congrArg Complex.ofReal b.symm).trans (F.real z hz))
    obtain ⟨n,rfl⟩ := F.fixed_int hz a h
    exact ⟨n,by ext i; simp [vector]⟩) (by
    rintro _ ⟨z,hz,a,rfl⟩ eq
    have h : z = 0 := by
      rw [← F.real z hz,show z.re = 0 by simpa using eq,Complex.ofReal_zero]
    rw [h]
    ext i
    simp [vector])

theorem mem_order [IsGalois ℚ K] {z : ℂ} (hz : z ∈ K) (a : IsIntegral ℤ z) :
    F.vector z ∈ F.order.toSubring := ⟨z,hz,a,rfl⟩

/-- In the chosen coordinates the norm of a nonzero d-number divides
the cube of its trace, including for rational elements. -/
theorem norm_dvd [IsGalois ℚ K] {z : ℂ} (hz : z ∈ K)
    (ratio : ∀ τ : G, IsIntegral ℤ (z / τ z)) (nonzero : ∀ i, F.vector z i ≠ 0) :
    ∃ n : ℤ, tr (F.vector z) ^ 3 = norm (F.vector z) * n := by
  let x := F.vector z
  have q₁ : x / turn x ∈ F.order.toSubring := by
    rw [show turn x = F.vector (F.σ z) from F.turn_vector hz,← F.vector_div hz (F.moves hz)]
    exact F.mem_order (K.div_mem hz (F.moves hz)) (ratio F.σ)
  have q₂ : x / turn (turn x) ∈ F.order.toSubring := by
    rw [show turn (turn x) = F.vector (F.σ (F.σ z)) by rw [show turn x = _ from F.turn_vector hz,
      F.turn_vector (F.moves hz)],← F.vector_div hz (F.moves (F.moves hz))]
    exact F.mem_order (K.div_mem hz (F.moves (F.moves hz))) (ratio (F.σ * F.σ))
  let y := 1 + turn (turn (x / turn x)) + turn (x / turn (turn x))
  have hy : y ∈ F.order.toSubring :=
    F.order.add_mem (F.order.add_mem F.order.one_mem (F.order.turns (F.order.turns q₁))) (F.order.turns q₂)
  have h (i : Fin 3) : x i * y i = tr x := by
    have h₀ : x 0 ≠ 0 := nonzero 0
    have h₁ : x 1 ≠ 0 := nonzero 1
    have h₂ : x 2 ≠ 0 := nonzero 2
    simp only [y,Pi.add_apply,Pi.one_apply]
    fin_cases i <;> simp [tr,turn] <;> field_simp <;> ring
  obtain ⟨n,hn⟩ := F.order.norm_int hy
  refine ⟨n,?_⟩
  change tr x ^ 3 = norm x * n
  rw [← hn, norm, norm]
  linear_combination -(x 1 * y 1 * x 2 * y 2) * h 0 - (tr x * x 2 * y 2) * h 1 - tr x ^ 2 * h 2

end Frame
end CatLib.CyclicCubic
