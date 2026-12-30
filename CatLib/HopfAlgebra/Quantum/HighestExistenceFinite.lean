/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:18:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestExistenceOrbit
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningHighest
public import Mathlib.Data.Set.Finite.List

/-! # Finite-dimensional translates of a highest-weight coefficient

Right multiplication by the positive and toral parts preserves the line
of the coefficient. Triangular spanning reduces every right translate
to a sum of translates by lowering words. Bounding their total divided
degree leaves a finite set after removing the zeroth divided powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig

set_option backward.isDefEq.respectTransparency false

universe u
variable {k ι : Type u} [Field k]

section
variable {A : Type*} [Ring A] [Algebra k A]

/-- Elements acting by scalars on the line of a coefficient under right translation. -/
def vacuumStabilizer (f : A →ₗ[k] k) : Subalgebra k A where
  carrier := {x | ∃ c : k, ∀ u, f (u * x) = c * f u}
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b * a, fun u => by rw [← mul_assoc, hb, ha, mul_assoc]⟩
  one_mem' := ⟨1,fun u => by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, fun u => by rw [mul_add, map_add, ha, hb, add_mul]⟩
  zero_mem' := ⟨0,fun u => by simp⟩
  algebraMap_mem' c := ⟨c, fun u => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul]⟩

theorem vacuumOrbit_mul_of_mem {f : A →ₗ[k] k} {x : A} (hx : x ∈ vacuumStabilizer f) :
    ∃ c : k, ∀ u, vacuumOrbit f (u*x) = c • vacuumOrbit f u := by
  obtain ⟨c,hc⟩ := hx
  refine ⟨c, fun u => LinearMap.ext fun y => ?_⟩
  change f (y * (u*x)) = c * f (y*u)
  rw [← mul_assoc, hc]

end

variable (D : Datum k ι)
local notation "S" => Specialized D

/-- Pascal recursion propagates membership through all integer shifts in
either direction from a single shift for each simple root. -/
theorem toralPart_le_of_shift (B : Subalgebra k S) (b : ι → ℤ)
    (ht : ∀ i, specialize D (torus D i) ∈ B)
    (hit : ∀ i, specialize D (torusInv D i) ∈ B)
    (hb : ∀ i t, toralBinomial D i (b i) (t+1) ∈ B) :
    toralPart D ≤ B := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,c,t,rfl⟩)
  · exact ht i
  · exact hit i
  induction t generalizing c with
  | zero => rw [toralBinomial_zero]; exact B.one_mem
  | succ t ih =>
    have step (d : ℤ) : toralBinomial D i (d+1) (t+1) ∈ B ↔
        toralBinomial D i d (t+1) ∈ B := by
      rw [toralBinomial_step D i d t]
      have hw : weight (D.param i) (t+1) ≠ 0 := Units.ne_zero _
      have hy := B.smul_mem (B.mul_mem (hit i) (ih d)) (weight (D.param i) (t-d))
      constructor
      · intro h
        have hz := B.smul_mem (B.sub_mem h hy) (weight (D.param i) (t+1))⁻¹
        rwa [add_sub_cancel_right, inv_smul_smul₀ hw] at hz
      · exact fun h => B.add_mem (B.smul_mem h _) hy
    induction c using Int.inductionOn' (b := b i) with
    | zero => exact hb i t
    | succ c _ hc => exact (step c).mpr hc
    | pred c _ hc => exact (step (c-1)).mp (by rwa [sub_add_cancel])

variable (a : ι → ℕ) (f : Specialized D →ₗ[k] k)

/-- All toral elements preserve the line of the coefficient, even at a
singular specialization. -/
theorem toralPart_le_vacuumStabilizer
    (ht : ∀ u i, f (u * specialize D (torus D i)) = weight (D.param i) (a i) * f u)
    (hb : ∀ u i t, f (u * toralBinomial D i (-(a i : ℤ)) (t+1)) = 0) :
    toralPart D ≤ vacuumStabilizer f := by
  apply toralPart_le_of_shift D _ (fun i => -(a i : ℤ))
  · exact fun i => ⟨_, fun u => ht u i⟩
  · intro i
    refine ⟨(weight (D.param i) (a i))⁻¹, fun u => ?_⟩
    have hw : weight (D.param i) (a i) ≠ 0 := Units.ne_zero _
    apply mul_left_cancel₀ hw
    rw [mul_inv_cancel_left₀ hw,
      ← ht, mul_assoc, show specialize D (torusInv D i) * specialize D (torus D i) = 1 from
        (generator_relations D).inv_left i, mul_one]
  · exact fun i t => ⟨0,fun u => by rw [hb, zero_mul]⟩

/-- The positive half acts by scalars when all positive divided powers annihilate. -/
theorem positive_le_vacuumStabilizer
    (he : ∀ u i n, f (u * dp D .pos i (n+1)) = 0) :
    rootPart D .pos ≤ vacuumStabilizer f := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i,n,rfl⟩
  cases n with
  | zero => rw [dp_zero]; exact (vacuumStabilizer f).one_mem
  | succ n => exact ⟨0,fun u => by rw [he, zero_mul]⟩

/-- Finitely many words have positive divided orders and bounded total degree. -/
theorem finite_dividedWords [Finite ι] (N : ℕ) :
    {w : List (ι × ℕ) | (∀ p ∈ w, 0 < p.2) ∧ (w.map Prod.snd).sum ≤ N}.Finite := by
  let φ : ι × Fin (N+1) → ι × ℕ := fun p => (p.1,p.2.val)
  refine ((List.finite_length_le (ι × Fin (N+1)) N).image (List.map φ)).subset ?_
  intro w hw
  obtain ⟨hp,hn⟩ := hw
  suffices h : ∃ v : List (ι × Fin (N+1)), v.length ≤ (w.map Prod.snd).sum ∧ v.map φ = w by
    obtain ⟨v,hv,he⟩ := h
    exact ⟨v,hv.trans hn,he⟩
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons p w ih =>
    simp only [List.map_cons,List.sum_cons] at hn ⊢
    have hp' := hp p (by simp)
    obtain ⟨v,hv,he⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (by omega)
    exact ⟨(p.1,⟨p.2,by omega⟩)::v, by rw [List.length_cons]; omega,
      by rw [List.map_cons,he]⟩

/-- For a vector stabilized up to scalars by the toral and positive parts,
it suffices to bound the translates by the negative part. -/
theorem vacuumOrbit_range_le {V : Submodule k (S →ₗ[k] k)}
    (ht : toralPart D ≤ vacuumStabilizer f)
    (hp : rootPart D .pos ≤ vacuumStabilizer f)
    (hneg : ∀ x ∈ rootPart D .neg, vacuumOrbit f x ∈ V) :
    LinearMap.range (vacuumOrbit f) ≤ V := by
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ triangularSpan D := by rw [triangularSpan_eq_top]; exact Submodule.mem_top
  refine (show triangularSpan D ≤ V.comap (vacuumOrbit f) from ?_) hx
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,h,hh,e,he,rfl⟩
  obtain ⟨c,hc⟩ := vacuumOrbit_mul_of_mem (ht hh)
  obtain ⟨d,hd⟩ := vacuumOrbit_mul_of_mem (hp he)
  change vacuumOrbit f (g*h*e) ∈ V
  rw [hd,hc]
  exact V.smul_mem _ (V.smul_mem _ (hneg g hg))

/-- To check containment on a root part, only test words of nonzero orders. -/
theorem rootPart_map_le_of_words {M : Type*} [AddCommGroup M] [Module k M] (s : Half)
    (T : S →ₗ[k] M) (V : Submodule k M)
    (hw : ∀ w : List (ι × ℕ), (∀ p ∈ w, 0 < p.2) →
      T (w.map (fun p => dp D s p.1 p.2)).prod ∈ V) {x} (hx : x ∈ rootPart D s) :
    T x ∈ V := by
  let d : ι × ℕ → S := fun p => dp D s p.1 p.2
  suffices H : ∀ w : List (ι × ℕ), (∀ p ∈ w, 0 < p.2) →
      T ((w.map d).prod * x) ∈ V by simpa using H [] (by simp)
  refine rootPart_induction D s (P := fun y => ∀ w : List (ι × ℕ), (∀ p ∈ w, 0 < p.2) →
    T ((w.map d).prod * y) ∈ V) hx ?_ ?_ ?_ ?_
  · intro w h; rw [mul_one]; exact hw w h
  · intro r y hy w h; rw [mul_smul_comm,map_smul]; exact V.smul_mem _ (hy w h)
  · intro y z hy hz w h; rw [mul_add,map_add]; exact V.add_mem (hy w h) (hz w h)
  · intro i n y hy w h
    cases n with
    | zero => rw [dp_zero,one_mul]; exact hy w h
    | succ n =>
      have he : ∀ p ∈ w ++ [(i,n+1)], 0 < p.2 := by
        intro p hp
        rcases List.mem_append.mp hp with hp|hp
        · exact h p hp
        · rw [List.mem_singleton.mp hp]; exact Nat.succ_pos _
      simpa [d,mul_assoc] using hy (w ++ [(i,n+1)]) he

/-- A highest-weight matrix coefficient has finite-dimensional right orbit
if it vanishes on all sufficiently long lowering words with arbitrary prefix. -/
theorem finiteDimensional_range_vacuumOrbit [Finite ι]
    (ht : ∀ u i, f (u * specialize D (torus D i)) = weight (D.param i) (a i) * f u)
    (he : ∀ u i n, f (u * dp D .pos i (n+1)) = 0)
    (hb : ∀ u i t, f (u * toralBinomial D i (-(a i : ℤ)) (t+1)) = 0)
    (hN : ∃ N : ℕ, ∀ w : List (ι × ℕ), N < (w.map Prod.snd).sum →
      ∀ u, f (u * (w.map (fun p => dp D .neg p.1 p.2)).prod) = 0) :
    FiniteDimensional k (LinearMap.range (vacuumOrbit f)) := by
  obtain ⟨N,hN⟩ := hN
  let gen : List (ι × ℕ) → (S →ₗ[k] k) := fun w =>
    vacuumOrbit f ((w.map (fun p => dp D .neg p.1 p.2)).prod)
  let U := Submodule.span k (gen '' {w | (∀ p ∈ w, 0 < p.2) ∧ (w.map Prod.snd).sum ≤ N})
  have : FiniteDimensional k U :=
    FiniteDimensional.span_of_finite k ((finite_dividedWords (ι := ι) N).image gen)
  refine Submodule.finiteDimensional_of_le (S₂ := U) (vacuumOrbit_range_le D f
    (toralPart_le_vacuumStabilizer D a f ht hb) (positive_le_vacuumStabilizer D f he) ?_)
  intro x hx
  refine rootPart_map_le_of_words D .neg (vacuumOrbit f) U ?_ hx
  intro w hw
  by_cases h : (w.map Prod.snd).sum ≤ N
  · exact Submodule.subset_span ⟨w,⟨hw,h⟩,rfl⟩
  · have hz : gen w = 0 := LinearMap.ext (fun u => hN w (not_le.mp h) u)
    change gen w ∈ U
    rw [hz]
    exact U.zero_mem

end CatLib.QuantumGroup.Lusztig
