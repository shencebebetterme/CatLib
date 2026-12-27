/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/BMW/MarkovFamily, Lemmas/BMW/Finite.
-/
module
-- Also adapted from Lemmas/BMW/RingTrace at the same revision.
public import CatLib.BraidGroup.BMW.Representation
public import CatLib.BraidGroup.BMW.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

/-!
# Markov families on the tower of Birman–Murakami–Wenzl algebras

The standard maps of the tower on generators, and the predicate `CatLib.BMWAlgebra.IsMarkovFamily`: a
family of linear maps from the algebras `CatLib.BMWAlgebra R a z n` to a commutative `R`-algebra that
satisfies the conditions of a Markov trace, written without dividing by the loop value.  Values
in an algebra other than `R` are needed to move such families between base rings.

Every element of the algebra on `n + 2` strands is a combination of products `u * c * v`, where
`u` and `v` come from the algebra on `n + 1` strands and `c` is `1`, the last crossing generator
or the last cup–cap generator (`CatLib.BMWAlgebra.mem_lastSpan`).  It follows that a Markov family is
determined by its defining conditions as soon as the loop value is invertible
(`CatLib.BMWAlgebra.IsMarkovFamily.ext_of_isUnit`).

Over a field in which the loop value is not zero, `CatLib.BMWAlgebra.IsMarkovFamily.shifted` and
`CatLib.BMWAlgebra.isMarkovFamily_unshift` pass between a Markov family and a family indexed from one
strand on that has the properties of a Markov trace written with the inverse of the loop value.
-/

namespace CatLib.BMWAlgebra

universe u w

section MarkovFamily

variable {R : Type u} [CommRing R] (a z : Rˣ)

/-- A family of linear maps `τ n` from the Birman–Murakami–Wenzl algebras on `n` strands to a
commutative `R`-algebra `M` is a Markov family when `τ 1 1 = 1`, the maps are compatible with
the tower, each is a trace, and for `x` on `n + 1` strands and the last generators on `n + 2`
strands `δ τ (x g) = a τ x`, `δ τ (x g⁻¹) = a⁻¹ τ x` and `δ τ (x e) = τ x`, where `δ` is the loop
value `CatLib.BMWAlgebra.delta a z`.  When `δ` is invertible these are the conditions
`τ (x g) = a δ⁻¹ τ x`, `τ (x g⁻¹) = a⁻¹ δ⁻¹ τ x`, `τ (x e) = δ⁻¹ τ x` of a Markov trace. -/
structure IsMarkovFamily {M : Type w} [CommRing M] [Algebra R M]
    (τ : ∀ n, CatLib.BMWAlgebra R a z n →ₗ[R] M) : Prop where
  one : τ 1 1 = 1
  tower : ∀ n (x : CatLib.BMWAlgebra R a z n), τ (n + 1) (incl a z (Nat.le_succ n) x) = τ n x
  comm : ∀ n (x y : CatLib.BMWAlgebra R a z n), τ n (x * y) = τ n (y * x)
  mul_g : ∀ n (x : CatLib.BMWAlgebra R a z (n + 1)),
    delta a z • τ (n + 2) (incl a z (Nat.le_succ (n + 1)) x *
      ((g a z (Fin.last n) : (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2))) =
        (a : R) • τ (n + 1) x
  mul_g_inv : ∀ n (x : CatLib.BMWAlgebra R a z (n + 1)),
    delta a z • τ (n + 2) (incl a z (Nat.le_succ (n + 1)) x *
      (((g a z (Fin.last n))⁻¹ : (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2))) =
        ((a⁻¹ : Rˣ) : R) • τ (n + 1) x
  mul_e : ∀ n (x : CatLib.BMWAlgebra R a z (n + 1)),
    delta a z • τ (n + 2) (incl a z (Nat.le_succ (n + 1)) x *
      (e a z (Fin.last n) : CatLib.BMWAlgebra R a z (n + 2))) = τ (n + 1) x

variable {a z}

/-- Composing a Markov family with a linear map that fixes `1` gives a Markov family. -/
theorem IsMarkovFamily.comp_linearMap {M : Type w} [CommRing M] [Algebra R M] {M' : Type*}
    [CommRing M'] [Algebra R M']
    {τ : ∀ n, CatLib.BMWAlgebra R a z n →ₗ[R] M} (h : IsMarkovFamily a z τ) (φ : M →ₗ[R] M')
    (hφ : φ 1 = 1) :
    IsMarkovFamily a z (fun n => φ ∘ₗ τ n) where
  one := by simp [h.one, hφ]
  tower n x := by simp [h.tower]
  comm n x y := by simp [h.comm n x y]
  mul_g n x := by
    simp only [LinearMap.comp_apply]
    rw [← map_smul, h.mul_g, map_smul]
  mul_g_inv n x := by
    simp only [LinearMap.comp_apply]
    rw [← map_smul, h.mul_g_inv, map_smul]
  mul_e n x := by
    simp only [LinearMap.comp_apply]
    rw [← map_smul, h.mul_e]

end MarkovFamily

section LastStrand

variable {R : Type u} [CommRing R] (a z : Rˣ)

/-- The standard maps of the tower compose. -/
theorem incl_incl {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : CatLib.BMWAlgebra R a z l) :
    incl a z h₂ (incl a z h₁ x) = incl a z (h₁.trans h₂) x := by
  have h : (incl a z h₂).comp (incl a z h₁) = incl a z (h₁.trans h₂) :=
    algHom_ext a z
      (fun i => by rw [AlgHom.comp_apply, incl_g, incl_g, incl_g]; rfl)
      (fun i => by rw [AlgHom.comp_apply, incl_e, incl_e, incl_e]; rfl)
  exact DFunLike.congr_fun h x

/-- On at most one strand every element of the algebra is a scalar. -/
theorem exists_algebraMap_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (x : CatLib.BMWAlgebra R a z n) :
    ∃ r : R, algebraMap R (CatLib.BMWAlgebra R a z n) r = x := by
  have hempty : ∀ i : Fin (n - 1), False := fun i => by have := i.2; omega
  refine CatLib.BMWAlgebra.induction a z (C := fun x => ∃ r, algebraMap R (CatLib.BMWAlgebra R a z n) r = x)
    (fun r => ⟨r, rfl⟩) (fun i => (hempty i).elim) (fun i => (hempty i).elim)
    (fun i => (hempty i).elim) ?_ ?_ x
  · rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, map_add _ _ _⟩
  · rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r * s, map_mul _ _ _⟩

/-- The image of the algebra on `n` strands in the algebra on `n + 2` strands commutes with the
last crossing generator and with the last cup–cap generator. -/
theorem commute_incl_last (n : ℕ) (x : CatLib.BMWAlgebra R a z n) :
    Commute (incl a z (Nat.le_add_right n 2) x)
        ((g a z (Fin.last n) : (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2)) ∧
      Commute (incl a z (Nat.le_add_right n 2) x)
        (e a z (Fin.last n) : CatLib.BMWAlgebra R a z (n + 2)) := by
  have hi : ∀ i : Fin (n - 1),
      (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i).val + 2 ≤
        (Fin.last n : Fin (n + 2 - 1)).val := by
    intro i
    have := i.2
    simp only [Fin.val_castLE, Fin.val_last]
    omega
  refine CatLib.BMWAlgebra.induction a z (C := fun x =>
    Commute (incl a z (Nat.le_add_right n 2) x)
        ((g a z (Fin.last n) : (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2)) ∧
      Commute (incl a z (Nat.le_add_right n 2) x)
        (e a z (Fin.last n) : CatLib.BMWAlgebra R a z (n + 2))) ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro r
    rw [AlgHom.commutes]
    exact ⟨Algebra.commute_algebraMap_left r _, Algebra.commute_algebraMap_left r _⟩
  · intro i
    rw [incl_g]
    exact ⟨g_comm a z _ _ (hi i), g_e_comm a z _ _ (hi i)⟩
  · intro i
    rw [incl_g_inv]
    have h1 : Commute ((g a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i) :
        (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2))
        ((g a z (Fin.last n) : (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2)) :=
      g_comm a z _ _ (hi i)
    have h2 : Commute ((g a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i) :
        (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2))
        (e a z (Fin.last n) : CatLib.BMWAlgebra R a z (n + 2)) :=
      g_e_comm a z _ _ (hi i)
    exact ⟨h1.units_inv_left, h2.units_inv_left⟩
  · intro i
    rw [incl_e]
    exact ⟨e_g_comm a z _ _ (hi i), e_comm a z _ _ (hi i)⟩
  · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [map_add]
    exact ⟨h1.add_left h3, h2.add_left h4⟩
  · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [map_mul]
    exact ⟨h1.mul_left h3, h2.mul_left h4⟩

/-- The last crossing generator of the algebra on `n + 2` strands, as an element. -/
abbrev gLast (n : ℕ) : CatLib.BMWAlgebra R a z (n + 2) :=
  ((g a z (Fin.last n) : (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2))

/-- The last cup–cap generator of the algebra on `n + 2` strands. -/
abbrev eLast (n : ℕ) : CatLib.BMWAlgebra R a z (n + 2) :=
  e a z (Fin.last n)

/-- The submodule of the algebra on `n + 2` strands spanned by the products `u * c * v`, where
`u` and `v` come from the algebra on `n + 1` strands and `c` is `1`, the last crossing generator
or the last cup–cap generator. -/
def lastSpan (n : ℕ) : Submodule R (CatLib.BMWAlgebra R a z (n + 2)) :=
  Submodule.span R {x | ∃ (u v : CatLib.BMWAlgebra R a z (n + 1)) (c : CatLib.BMWAlgebra R a z (n + 2)),
    (c = 1 ∨ c = gLast a z n ∨ c = eLast a z n) ∧
      x = incl a z (Nat.le_succ (n + 1)) u * c * incl a z (Nat.le_succ (n + 1)) v}

variable {a z}

/-- A product `u * c * v` of the spanning set lies in the span. -/
theorem mul_mul_mem_lastSpan {n : ℕ} (u v : CatLib.BMWAlgebra R a z (n + 1))
    {c : CatLib.BMWAlgebra R a z (n + 2)} (hc : c = 1 ∨ c = gLast a z n ∨ c = eLast a z n) :
    incl a z (Nat.le_succ (n + 1)) u * c * incl a z (Nat.le_succ (n + 1)) v ∈ lastSpan a z n :=
  Submodule.subset_span ⟨u, v, c, hc, rfl⟩

/-- The element `1` and the last two generators lie in the span. -/
theorem mem_lastSpan_of_mid {n : ℕ} {c : CatLib.BMWAlgebra R a z (n + 2)}
    (hc : c = 1 ∨ c = gLast a z n ∨ c = eLast a z n) : c ∈ lastSpan a z n := by
  have h := mul_mul_mem_lastSpan (1 : CatLib.BMWAlgebra R a z (n + 1)) 1 hc
  rwa [map_one, one_mul, mul_one] at h

/-- The span is stable under left multiplication by the image of the algebra on `n + 1`
strands. -/
theorem incl_mul_mem_lastSpan {n : ℕ} (w : CatLib.BMWAlgebra R a z (n + 1))
    {s : CatLib.BMWAlgebra R a z (n + 2)} (hs : s ∈ lastSpan a z n) :
    incl a z (Nat.le_succ (n + 1)) w * s ∈ lastSpan a z n := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, c, hc, rfl⟩ := hx
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    exact mul_mul_mem_lastSpan _ _ hc
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- The span is stable under right multiplication by the image of the algebra on `n + 1`
strands. -/
theorem mul_incl_mem_lastSpan {n : ℕ} (w : CatLib.BMWAlgebra R a z (n + 1))
    {s : CatLib.BMWAlgebra R a z (n + 2)} (hs : s ∈ lastSpan a z n) :
    s * incl a z (Nat.le_succ (n + 1)) w ∈ lastSpan a z n := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, c, hc, rfl⟩ := hx
    rw [mul_assoc, ← map_mul]
    exact mul_mul_mem_lastSpan _ _ hc
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- A product of two of the last generators is a combination of `1` and the last generators. -/
theorem last_mul_last_mem {n : ℕ} {X Y : CatLib.BMWAlgebra R a z (n + 2)}
    (hX : X = gLast a z n ∨ X = eLast a z n) (hY : Y = gLast a z n ∨ Y = eLast a z n) :
    X * Y ∈ lastSpan a z n := by
  have h1 : (1 : CatLib.BMWAlgebra R a z (n + 2)) ∈ lastSpan a z n := mem_lastSpan_of_mid (Or.inl rfl)
  have hg : gLast a z n ∈ lastSpan a z n := mem_lastSpan_of_mid (Or.inr (Or.inl rfl))
  have he : eLast a z n ∈ lastSpan a z n := mem_lastSpan_of_mid (Or.inr (Or.inr rfl))
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · rw [gLast, g_mul_g]
    exact sub_mem (Submodule.smul_mem _ _ (add_mem hg (Submodule.smul_mem _ _ he))) h1
  · rw [gLast, eLast, g_mul_e]
    exact Submodule.smul_mem _ _ he
  · rw [gLast, eLast, e_mul_g]
    exact Submodule.smul_mem _ _ he
  · rw [eLast, e_mul_e]
    exact Submodule.smul_mem _ _ he

/-- Between two of the last generators on `n + 3` strands, the image of `1` or of a last
generator on `n + 2` strands can be removed, by the relations between neighbours. -/
theorem last_mul_incl_mid_mul_last_mem {n : ℕ} {c : CatLib.BMWAlgebra R a z (n + 2)}
    (hc : c = 1 ∨ c = gLast a z n ∨ c = eLast a z n)
    {X Y : CatLib.BMWAlgebra R a z (n + 1 + 2)}
    (hX : X = gLast a z (n + 1) ∨ X = eLast a z (n + 1))
    (hY : Y = gLast a z (n + 1) ∨ Y = eLast a z (n + 1)) :
    X * incl a z (Nat.le_succ (n + 1 + 1)) c * Y ∈ lastSpan a z (n + 1) := by
  have hpL : (Fin.last (n + 1) : Fin (n + 1 + 2 - 1)).val =
      (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
        (Fin.last n : Fin (n + 1 + 1 - 1))).val + 1 := by
    simp only [Fin.val_castLE, Fin.val_last]
  have hιg : incl a z (Nat.le_succ (n + 1 + 1)) (gLast a z n) =
      ((g a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
        (Fin.last n : Fin (n + 1 + 1 - 1))) : (CatLib.BMWAlgebra R a z (n + 1 + 2))ˣ) :
          CatLib.BMWAlgebra R a z (n + 1 + 2)) := incl_g a z _ _
  have hιgi : incl a z (Nat.le_succ (n + 1 + 1))
      (((g a z (Fin.last n))⁻¹ : (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2)) =
      (((g a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
        (Fin.last n : Fin (n + 1 + 1 - 1))))⁻¹ : (CatLib.BMWAlgebra R a z (n + 1 + 2))ˣ) :
          CatLib.BMWAlgebra R a z (n + 1 + 2)) := incl_g_inv a z _ _
  have hιe : incl a z (Nat.le_succ (n + 1 + 1)) (eLast a z n) =
      e a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
        (Fin.last n : Fin (n + 1 + 1 - 1))) := incl_e a z _ _
  have hL : eLast a z (n + 1) ∈ lastSpan a z (n + 1) :=
    mem_lastSpan_of_mid (Or.inr (Or.inr rfl))
  rcases hc with rfl | rfl | rfl
  · rw [map_one, mul_one]
    exact last_mul_last_mem hX hY
  · rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · rw [hιg, ← g_braid a z _ _ hpL, ← hιg]
      exact mul_mul_mem_lastSpan _ _ (Or.inr (Or.inl rfl))
    · rw [hιg, g_g_e a z _ _ (Or.inr hpL), ← hιe]
      exact incl_mul_mem_lastSpan _ hL
    · rw [hιg, e_g_g a z _ _ (Or.inr hpL), ← hιe]
      exact mul_incl_mem_lastSpan _ hL
    · rw [hιg, e_g_e a z _ _ (Or.inr hpL)]
      exact Submodule.smul_mem _ _ hL
  · rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · rw [hιe, g_e_g a z _ _ (Or.inl hpL), ← hιgi]
      exact mul_mul_mem_lastSpan _ _ (Or.inr (Or.inr rfl))
    · rw [hιe, g_e_e a z _ _ (Or.inl hpL), ← hιgi]
      exact incl_mul_mem_lastSpan _ hL
    · rw [hιe, e_e_g a z _ _ (Or.inl hpL), ← hιgi]
      exact mul_incl_mem_lastSpan _ hL
    · rw [hιe, e_e_e a z _ _ (Or.inr hpL)]
      exact hL

/-- Between two of the last generators on `n + 3` strands, the image of an element that lies
in the span on `n + 2` strands can be moved out. -/
theorem last_mul_incl_mul_last_mem_of_mem {n : ℕ} {u : CatLib.BMWAlgebra R a z (n + 2)}
    (hu : u ∈ lastSpan a z n) {X Y : CatLib.BMWAlgebra R a z (n + 1 + 2)}
    (hX : X = gLast a z (n + 1) ∨ X = eLast a z (n + 1))
    (hY : Y = gLast a z (n + 1) ∨ Y = eLast a z (n + 1)) :
    X * incl a z (Nat.le_succ (n + 1 + 1)) u * Y ∈ lastSpan a z (n + 1) := by
  have hcomm : ∀ (p : CatLib.BMWAlgebra R a z (n + 1)) (W : CatLib.BMWAlgebra R a z (n + 1 + 2)),
      (W = gLast a z (n + 1) ∨ W = eLast a z (n + 1)) →
        Commute (incl a z (Nat.le_succ (n + 1 + 1)) (incl a z (Nat.le_succ (n + 1)) p)) W := by
    intro p W hW
    rw [incl_incl]
    rcases hW with rfl | rfl
    · exact (commute_incl_last a z (n + 1) p).1
    · exact (commute_incl_last a z (n + 1) p).2
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, c, hc, rfl⟩ := hx
    have h1 := hcomm p X hX
    have h2 := hcomm q Y hY
    have key : X * incl a z (Nat.le_succ (n + 1 + 1))
          (incl a z (Nat.le_succ (n + 1)) p * c * incl a z (Nat.le_succ (n + 1)) q) * Y =
        incl a z (Nat.le_succ (n + 1 + 1)) (incl a z (Nat.le_succ (n + 1)) p) *
          (X * incl a z (Nat.le_succ (n + 1 + 1)) c * Y) *
            incl a z (Nat.le_succ (n + 1 + 1)) (incl a z (Nat.le_succ (n + 1)) q) := by
      rw [map_mul, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc X, ← h1.eq, h2.eq]
      simp only [mul_assoc]
    rw [key]
    exact mul_incl_mem_lastSpan _
      (incl_mul_mem_lastSpan _ (last_mul_incl_mid_mul_last_mem hc hX hY))
  | zero => rw [map_zero, mul_zero, zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, mul_add, add_mul]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

/-- Between two of the last generators on two strands, a scalar can be moved out. -/
theorem last_mul_incl_mul_last_mem_zero (u : CatLib.BMWAlgebra R a z (0 + 1))
    {X Y : CatLib.BMWAlgebra R a z (0 + 2)}
    (hX : X = gLast a z 0 ∨ X = eLast a z 0) (hY : Y = gLast a z 0 ∨ Y = eLast a z 0) :
    X * incl a z (Nat.le_succ (0 + 1)) u * Y ∈ lastSpan a z 0 := by
  obtain ⟨r, rfl⟩ := exists_algebraMap_eq_of_le_one a z (le_refl 1) u
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  exact Submodule.smul_mem _ r (last_mul_last_mem hX hY)

/-- If the images of the algebra on `n + 1` strands can be moved out from between two of the last
generators, then the span is the whole algebra on `n + 2` strands. -/
theorem mem_lastSpan_of_forall {n : ℕ}
    (F : ∀ (u : CatLib.BMWAlgebra R a z (n + 1)) (X Y : CatLib.BMWAlgebra R a z (n + 2)),
      (X = gLast a z n ∨ X = eLast a z n) → (Y = gLast a z n ∨ Y = eLast a z n) →
        X * incl a z (Nat.le_succ (n + 1)) u * Y ∈ lastSpan a z n)
    (x : CatLib.BMWAlgebra R a z (n + 2)) : x ∈ lastSpan a z n := by
  have h1 : (1 : CatLib.BMWAlgebra R a z (n + 2)) ∈ lastSpan a z n := mem_lastSpan_of_mid (Or.inl rfl)
  -- left multiplication by one of the last generators preserves the span
  have hlast : ∀ X : CatLib.BMWAlgebra R a z (n + 2), (X = gLast a z n ∨ X = eLast a z n) →
      ∀ s ∈ lastSpan a z n, X * s ∈ lastSpan a z n := by
    intro X hX s hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, v, c, hc, rfl⟩ := hy
      rcases hc with rfl | hc
      · have h := mul_mul_mem_lastSpan (1 : CatLib.BMWAlgebra R a z (n + 1)) (u * v)
          (c := X) (Or.inr hX)
        rw [map_one, one_mul, map_mul] at h
        rwa [mul_one]
      · rw [← mul_assoc, ← mul_assoc]
        exact mul_incl_mem_lastSpan _ (F u X c hX hc)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  -- every generator on `n + 2` strands is a last generator or comes from `n + 1` strands
  have hgen : ∀ i : Fin (n + 2 - 1), i = Fin.last n ∨
      ∃ j : Fin (n + 1 - 1), i = Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1)) 1) j := by
    intro i
    rcases Nat.lt_or_ge i.val n with h | h
    · exact Or.inr ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · refine Or.inl (Fin.ext ?_)
      have := i.2
      simp only [Fin.val_last]
      omega
  have hg : ∀ i : Fin (n + 2 - 1), ∀ s ∈ lastSpan a z n,
      ((g a z i : (CatLib.BMWAlgebra R a z (n + 2))ˣ) : CatLib.BMWAlgebra R a z (n + 2)) * s ∈
        lastSpan a z n := by
    intro i s hs
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact hlast _ (Or.inl rfl) s hs
    · rw [← incl_g a z (Nat.le_succ (n + 1)) j]
      exact incl_mul_mem_lastSpan _ hs
  have he : ∀ i : Fin (n + 2 - 1), ∀ s ∈ lastSpan a z n,
      (e a z i : CatLib.BMWAlgebra R a z (n + 2)) * s ∈ lastSpan a z n := by
    intro i s hs
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact hlast _ (Or.inr rfl) s hs
    · rw [← incl_e a z (Nat.le_succ (n + 1)) j]
      exact incl_mul_mem_lastSpan _ hs
  have key : ∀ s ∈ lastSpan a z n, x * s ∈ lastSpan a z n := by
    refine CatLib.BMWAlgebra.induction a z (C := fun x => ∀ s ∈ lastSpan a z n, x * s ∈ lastSpan a z n)
      ?_ hg ?_ he ?_ ?_ x
    · intro r s hs
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hs
    · intro i s hs
      rw [eq_sub_of_add_eq' (skein a z i), sub_mul, smul_mul_assoc, add_mul, one_mul]
      exact sub_mem (Submodule.smul_mem _ _ (add_mem hs (he i s hs))) (hg i s hs)
    · intro x y hx hy s hs
      rw [add_mul]
      exact add_mem (hx s hs) (hy s hs)
    · intro x y hx hy s hs
      rw [mul_assoc]
      exact hx _ (hy s hs)
  have := key 1 h1
  rwa [mul_one] at this

variable (a z)

/-- Every element of the algebra on `n + 2` strands is a combination of products `u * c * v`,
where `u` and `v` come from the algebra on `n + 1` strands and `c` is `1`, the last crossing
generator or the last cup–cap generator. -/
theorem mem_lastSpan (n : ℕ) (x : CatLib.BMWAlgebra R a z (n + 2)) : x ∈ lastSpan a z n := by
  induction n with
  | zero =>
    exact mem_lastSpan_of_forall (fun u X Y hX hY => last_mul_incl_mul_last_mem_zero u hX hY) x
  | succ n ih =>
    exact mem_lastSpan_of_forall
      (fun u X Y hX hY => last_mul_incl_mul_last_mem_of_mem (ih u) hX hY) x

variable {a z}

/-- A linear relation on the targets of two Markov families holds on corresponding
values as soon as it contains the pair of units. This is the common induction for uniqueness
and descent of the values to a scalar subring. -/
theorem IsMarkovFamily.induction₂ {M M' : Type*} [CommRing M] [CommRing M']
    [Algebra R M] [Algebra R M'] {τ : ∀ n, CatLib.BMWAlgebra R a z n →ₗ[R] M}
    {τ' : ∀ n, CatLib.BMWAlgebra R a z n →ₗ[R] M'} (hδ : IsUnit (delta a z))
    (h : IsMarkovFamily a z τ) (h' : IsMarkovFamily a z τ') (P : M → M' → Prop)
    (hone : P 1 1) (hadd : ∀ x x' y y', P x x' → P y y' → P (x + y) (x' + y'))
    (hsmul : ∀ (r : R) x x', P x x' → P (r • x) (r • x')) :
    ∀ n x, P (τ n x) (τ' n x) := by
  have hcancel : ∀ x x', P (delta a z • x) (delta a z • x') → P x x' := by
    intro x x' hx
    have hy := hsmul ((hδ.unit⁻¹ : Rˣ) : R) _ _ hx
    simpa only [smul_smul, hδ.val_inv_mul, one_smul] using hy
  have succ : ∀ n x, P (τ (n + 1) x) (τ' (n + 1) x) := by
    intro n
    induction n with
    | zero =>
      intro x
      obtain ⟨r, rfl⟩ := exists_algebraMap_eq_of_le_one a z (le_refl 1) x
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h.one, h'.one]
      exact hsmul _ _ _ hone
    | succ n ih =>
      intro x
      have hx := mem_lastSpan a z n x
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, v, c, hc, rfl⟩ := hy
        rw [h.comm, h'.comm, ← mul_assoc, ← map_mul]
        rcases hc with rfl | rfl | rfl
        · rw [mul_one, h.tower, h'.tower]
          exact ih _
        · apply hcancel
          rw [h.mul_g, h'.mul_g]
          exact hsmul _ _ _ (ih _)
        · apply hcancel
          rw [h.mul_e, h'.mul_e]
          exact ih _
      | zero =>
        rw [map_zero, map_zero]
        simpa using hsmul 0 _ _ hone
      | add y y' _ _ hy hy' =>
        rw [map_add, map_add]
        exact hadd _ _ _ _ hy hy'
      | smul r y _ hy =>
        rw [map_smul, map_smul]
        exact hsmul _ _ _ hy
  rintro (_ | n) x
  · rw [← h.tower 0 x, ← h'.tower 0 x]
    exact succ 0 _
  · exact succ n x

/-- A Markov family is determined by its defining conditions when the loop value is
invertible: two Markov families with values in the same algebra are equal. -/
theorem IsMarkovFamily.ext_of_isUnit {M : Type w} [CommRing M] [Algebra R M]
    {τ τ' : ∀ n, CatLib.BMWAlgebra R a z n →ₗ[R] M} (hδ : IsUnit (delta a z))
    (h : IsMarkovFamily a z τ) (h' : IsMarkovFamily a z τ') : τ = τ' := by
  funext n
  ext x
  exact IsMarkovFamily.induction₂ hδ h h' Eq rfl (by intros; subst_vars; rfl)
    (by intros; subst_vars; rfl) n x

end LastStrand

section ShiftedRing

variable {R : Type*} [CommRing R] {a z δ : Rˣ} (hδ : (δ : R) = delta a z)
include hδ

/-- If the loop value is a unit `δ`, a Markov family, read from one strand on, has the properties
of a Markov trace in the form with the inverse of the loop value. -/
theorem IsMarkovFamily.shifted_of_unit {τ : ∀ n, CatLib.BMWAlgebra R a z n →ₗ[R] R}
    (h : IsMarkovFamily a z τ) :
    τ 1 1 = 1 ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra R a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x) = τ (n + 1) x) ∧
      (∀ (n : ℕ) (x y : CatLib.BMWAlgebra R a z (n + 1)), τ (n + 1) (x * y) = τ (n + 1) (y * x)) ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra R a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (g a z (Fin.last n) : (CatLib.BMWAlgebra R a z (n + 1 + 1))ˣ)) =
          (a : R) * (δ⁻¹ : Rˣ) * τ (n + 1) x ∧
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            ((g a z (Fin.last n))⁻¹ : (CatLib.BMWAlgebra R a z (n + 1 + 1))ˣ)) =
          (a⁻¹ : Rˣ) * (δ⁻¹ : Rˣ) * τ (n + 1) x) ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra R a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (e a z (Fin.last n) : CatLib.BMWAlgebra R a z (n + 1 + 1))) =
          (δ⁻¹ : Rˣ) * τ (n + 1) x) := by
  refine ⟨h.one, fun n x => h.tower (n + 1) x, fun n x y => h.comm (n + 1) x y,
    fun n x => ⟨?_, ?_⟩, fun n x => ?_⟩
  · have := h.mul_g n x
    rw [← hδ, smul_eq_mul, smul_eq_mul] at this
    rw [mul_assoc, mul_left_comm, ← this, Units.inv_mul_cancel_left]
  · have := h.mul_g_inv n x
    rw [← hδ, smul_eq_mul, smul_eq_mul] at this
    rw [mul_assoc, mul_left_comm, ← this, Units.inv_mul_cancel_left]
  · have := h.mul_e n x
    rw [← hδ, smul_eq_mul] at this
    rw [← this, Units.inv_mul_cancel_left]

omit hδ in
/-- A family of linear maps on the algebras on one strand or more, extended to the algebra on no
strand through the standard map of the tower. -/
noncomputable def unshift (tr : ∀ n : ℕ, CatLib.BMWAlgebra R a z (n + 1) →ₗ[R] R) :
    ∀ n : ℕ, CatLib.BMWAlgebra R a z n →ₗ[R] R
  | 0 => tr 0 ∘ₗ (incl a z (Nat.le_succ 0)).toLinearMap
  | n + 1 => tr n

/-- If the loop value is a unit `δ`, a family of linear maps on the algebras on one strand or more
that has the properties of a Markov trace, in the form with the inverse of the loop value, extends
to a Markov family. -/
theorem isMarkovFamily_unshift_of_unit {tr : ∀ n : ℕ, CatLib.BMWAlgebra R a z (n + 1) →ₗ[R] R}
    (h : tr 0 1 = 1 ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra R a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x) = tr n x) ∧
      (∀ (n : ℕ) (x y : CatLib.BMWAlgebra R a z (n + 1)), tr n (x * y) = tr n (y * x)) ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra R a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (g a z (Fin.last n) : (CatLib.BMWAlgebra R a z (n + 1 + 1))ˣ)) =
          (a : R) * (δ⁻¹ : Rˣ) * tr n x ∧
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            ((g a z (Fin.last n))⁻¹ : (CatLib.BMWAlgebra R a z (n + 1 + 1))ˣ)) =
          (a⁻¹ : Rˣ) * (δ⁻¹ : Rˣ) * tr n x) ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra R a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (e a z (Fin.last n) : CatLib.BMWAlgebra R a z (n + 1 + 1))) =
          (δ⁻¹ : Rˣ) * tr n x)) :
    IsMarkovFamily a z (unshift tr) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun n x => ?_, fun n x y => ?_, fun n x => ?_, fun n x => ?_, fun n x => ?_⟩
  · cases n with
    | zero => rfl
    | succ n => exact h2 n x
  · cases n with
    | zero =>
      change tr 0 (incl a z (Nat.le_succ 0) (x * y)) = tr 0 (incl a z (Nat.le_succ 0) (y * x))
      rw [map_mul (incl a z (Nat.le_succ 0)), map_mul (incl a z (Nat.le_succ 0)), h3]
    | succ n => exact h3 n x y
  · change delta a z • tr (n + 1) _ = (a : R) • tr n x
    rw [(h4 n x).1, ← hδ, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_assoc,
      Units.inv_mul_cancel_left]
  · change delta a z • tr (n + 1) _ = ((a⁻¹ : Rˣ) : R) • tr n x
    rw [(h4 n x).2, ← hδ, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_assoc,
      Units.inv_mul_cancel_left]
  · change delta a z • tr (n + 1) _ = tr n x
    rw [h5 n x, ← hδ, smul_eq_mul, Units.mul_inv_cancel_left]

end ShiftedRing

section Shifted

variable {K : Type*} [Field K] {a z : Kˣ}

/-- The loop value, written with division. -/
theorem delta_eq_div (a z : Kˣ) : delta a z = ((a : K) + (a : K)⁻¹) / (z : K) - 1 := by
  simp [delta, div_eq_mul_inv]

/-- A Markov family, read from one strand on, has the properties of a Markov trace in the form
with the inverse of the loop value. -/
theorem IsMarkovFamily.shifted {τ : ∀ n, CatLib.BMWAlgebra K a z n →ₗ[K] K} (h : IsMarkovFamily a z τ)
    {δ : K} (hδ : δ = ((a : K) + (a : K)⁻¹) / (z : K) - 1) (hδ0 : δ ≠ 0) :
    τ 1 1 = 1 ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra K a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x) = τ (n + 1) x) ∧
      (∀ (n : ℕ) (x y : CatLib.BMWAlgebra K a z (n + 1)), τ (n + 1) (x * y) = τ (n + 1) (y * x)) ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra K a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (g a z (Fin.last n) : (CatLib.BMWAlgebra K a z (n + 1 + 1))ˣ)) =
          (a : K) * δ⁻¹ * τ (n + 1) x ∧
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            ((g a z (Fin.last n))⁻¹ : (CatLib.BMWAlgebra K a z (n + 1 + 1))ˣ)) =
          (a : K)⁻¹ * δ⁻¹ * τ (n + 1) x) ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra K a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (e a z (Fin.last n) : CatLib.BMWAlgebra K a z (n + 1 + 1))) =
          δ⁻¹ * τ (n + 1) x) := by
  have hd : ((Units.mk0 δ hδ0 : Kˣ) : K) = delta a z := hδ.trans (delta_eq_div a z).symm
  simpa only [Units.val_inv_eq_inv_val, Units.val_mk0] using h.shifted_of_unit hd

/-- A family of linear maps on the algebras on one strand or more that has the properties of a
Markov trace, in the form with the inverse of the loop value, extends to a Markov family. -/
theorem isMarkovFamily_unshift {tr : ∀ n : ℕ, CatLib.BMWAlgebra K a z (n + 1) →ₗ[K] K}
    {δ : K} (hδ : δ = ((a : K) + (a : K)⁻¹) / (z : K) - 1) (hδ0 : δ ≠ 0)
    (h : tr 0 1 = 1 ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra K a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x) = tr n x) ∧
      (∀ (n : ℕ) (x y : CatLib.BMWAlgebra K a z (n + 1)), tr n (x * y) = tr n (y * x)) ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra K a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (g a z (Fin.last n) : (CatLib.BMWAlgebra K a z (n + 1 + 1))ˣ)) =
          (a : K) * δ⁻¹ * tr n x ∧
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            ((g a z (Fin.last n))⁻¹ : (CatLib.BMWAlgebra K a z (n + 1 + 1))ˣ)) =
          (a : K)⁻¹ * δ⁻¹ * tr n x) ∧
      (∀ (n : ℕ) (x : CatLib.BMWAlgebra K a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (e a z (Fin.last n) : CatLib.BMWAlgebra K a z (n + 1 + 1))) =
          δ⁻¹ * tr n x)) :
    IsMarkovFamily a z (unshift tr) := by
  have hd : ((Units.mk0 δ hδ0 : Kˣ) : K) = delta a z := hδ.trans (delta_eq_div a z).symm
  exact isMarkovFamily_unshift_of_unit hd (by simpa only [Units.val_inv_eq_inv_val,
    Units.val_mk0] using h)

end Shifted

end CatLib.BMWAlgebra

/-!
# The Birman–Murakami–Wenzl algebras are finitely generated modules

`CatLib.BMWAlgebra.finite`: over any commutative ring of coefficients the algebra on `n` strands is a
finitely generated module. On at most one strand the algebra consists of scalars; the algebra on
`n + 2` strands is spanned by the products `u * c * v`, where `u` and `v` come from the algebra
on `n + 1` strands and `c` is `1`, the last crossing generator or the last cup–cap generator
(`CatLib.BMWAlgebra.mem_lastSpan`), so it is the image of three copies of the tensor square of the
algebra on `n + 1` strands.
-/

namespace CatLib.BMWAlgebra

universe u

section Finite

variable {R : Type u} [CommRing R] (a z : Rˣ)

/-- The algebra on at most one strand is a finite module: it consists of scalars. -/
theorem finite_of_le_one {n : ℕ} (hn : n ≤ 1) : Module.Finite R (CatLib.BMWAlgebra R a z n) :=
  Module.Finite.of_surjective (Algebra.linearMap R (CatLib.BMWAlgebra R a z n))
    (exists_algebraMap_eq_of_le_one a z hn)

/-- The Birman–Murakami–Wenzl algebra on `n` strands is a finitely generated module over its
ring of coefficients: by `CatLib.BMWAlgebra.mem_lastSpan` the algebra on `n + 2` strands is spanned by
the products `u * c * v` with `u`, `v` in a finite spanning set of the algebra on `n + 1`
strands and `c` one of `1`, the last crossing generator and the last cup–cap generator. -/
theorem finite (n : ℕ) : Module.Finite R (CatLib.BMWAlgebra R a z n) := by
  induction n with
  | zero => exact finite_of_le_one a z (Nat.zero_le 1)
  | succ n ih =>
    rcases n with _ | n
    · exact finite_of_le_one a z le_rfl
    · let B : CatLib.BMWAlgebra R a z (n + 2) → (CatLib.BMWAlgebra R a z (n + 1) →ₗ[R]
          CatLib.BMWAlgebra R a z (n + 1) →ₗ[R] CatLib.BMWAlgebra R a z (n + 2)) := fun c =>
        LinearMap.mk₂ R
          (fun u v => incl a z (Nat.le_succ (n + 1)) u * c * incl a z (Nat.le_succ (n + 1)) v)
          (fun u u' v => by rw [map_add, add_mul, add_mul])
          (fun r u v => by rw [map_smul, smul_mul_assoc, smul_mul_assoc])
          (fun u v v' => by rw [map_add, mul_add])
          (fun r u v => by rw [map_smul, mul_smul_comm])
      have hB : ∀ c u v, B c u v =
          incl a z (Nat.le_succ (n + 1)) u * c * incl a z (Nat.le_succ (n + 1)) v :=
        fun c u v => rfl
      let Φ : (TensorProduct R (CatLib.BMWAlgebra R a z (n + 1)) (CatLib.BMWAlgebra R a z (n + 1)) ×
          TensorProduct R (CatLib.BMWAlgebra R a z (n + 1)) (CatLib.BMWAlgebra R a z (n + 1)) ×
          TensorProduct R (CatLib.BMWAlgebra R a z (n + 1)) (CatLib.BMWAlgebra R a z (n + 1))) →ₗ[R]
          CatLib.BMWAlgebra R a z (n + 2) :=
        (TensorProduct.lift (B 1)).coprod ((TensorProduct.lift (B (gLast a z n))).coprod
          (TensorProduct.lift (B (eLast a z n))))
      refine Module.Finite.of_surjective Φ fun x => ?_
      have hx : x ∈ lastSpan a z n := mem_lastSpan a z n x
      have hle : lastSpan a z n ≤ LinearMap.range Φ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, v, c, hc, rfl⟩
        rcases hc with rfl | rfl | rfl
        · refine ⟨(TensorProduct.tmul R u v, 0, 0), ?_⟩
          simp only [Φ, LinearMap.coprod_apply, TensorProduct.lift.tmul, map_zero, add_zero, hB]
        · refine ⟨(0, TensorProduct.tmul R u v, 0), ?_⟩
          simp only [Φ, LinearMap.coprod_apply, TensorProduct.lift.tmul, map_zero, add_zero,
            zero_add, hB]
        · refine ⟨(0, 0, TensorProduct.tmul R u v), ?_⟩
          simp only [Φ, LinearMap.coprod_apply, TensorProduct.lift.tmul, map_zero, zero_add, hB]
      exact hle hx

end Finite

end CatLib.BMWAlgebra
