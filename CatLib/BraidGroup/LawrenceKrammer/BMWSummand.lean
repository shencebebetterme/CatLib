/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/LawrenceKrammer/BMWSummand, Lemmas/LawrenceKrammer/SummandRep, LawrenceKrammer/BMWSummand/Proofs.
-/
module

public import CatLib.BraidGroup.BMW.Representation
public import CatLib.BraidGroup.BMW.KrammerModule
public import CatLib.BraidGroup.BMW.KrammerSummand
public import CatLib.BraidGroup.LawrenceKrammer.Irreducible
public import Mathlib.RepresentationTheory.Intertwining

@[expose] public section

/-!
# The Lawrence–Krammer module is a summand of the Birman–Murakami–Wenzl algebra

Over a field, for parameters as in Zinno's theorem, the Lawrence–Krammer module on `n ≥ 2`
strands embeds into the Birman–Murakami–Wenzl algebra on `n` strands, compatibly with the
actions of the algebra, and the image has a complement that is a left ideal.

The proof is an induction on the number of strands, which constructs at the same time an
element of the algebra on which every crossing generator acts by `κ` and on which the trivial
character is `1` (the analogue of the symmetriser of the Hecke algebra). The induction step is
`CatLib.BMWAlgebra.exists_summand` and `CatLib.BMWAlgebra.exists_symmetrizer`.

The first section defines a linear form used in the induction: the sum of the coordinates of
the pairs `(0, k)` is a linear form on the space of the Lawrence–Krammer representation that is
invariant under every generator `σ i` with `i ≥ 1`, for all values of the parameters `q` and
`t`, and it takes the value `1` on the basis vector of the pair `(0, 1)`.
-/

namespace CatLib.LawrenceKrammer

open Finsupp

open scoped Matrix

variable {R : Type*} [CommRing R] (q t : R)

/-- The linear form on the free module on `ℕ × ℕ` that sums the coordinates of the pairs
`(0, k)`. -/
noncomputable def firstSum : (ℕ × ℕ →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun p : ℕ × ℕ => if p.1 = 0 then 1 else 0

/-- The value of `firstSum` on a basis vector. -/
theorem firstSum_single (c d : ℕ) :
    firstSum (single (c, d) (1 : R)) = if c = 0 then 1 else 0 := by
  simp [firstSum, linearCombination_single]

/-- The form `firstSum` is invariant under the generators with index `i ≥ 1`. -/
theorem firstSum_act {i c d : ℕ} (hi : 1 ≤ i) (hcd : c < d) :
    firstSum (act q t i (single (c, d) 1)) = firstSum (single (c, d) (1 : R)) := by
  have hc : c < i ∨ c = i ∨ c = i + 1 ∨ i + 1 < c := by omega
  have hd : d < i ∨ d = i ∨ d = i + 1 ∨ i + 1 < d := by omega
  rcases hc with hc | rfl | rfl | hc <;> rcases hd with hd | rfl | rfl | hd <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [map_add, map_sub, map_smul, act_fix, act_two, act_three,
        act_four, act_five, act_six, firstSum_single, smul_eq_mul];
       all_goals (split_ifs <;> first | ring1 | (exfalso; omega)))

/-- The linear form on coordinate vectors indexed by the pairs `(j, k)`, `j < k < n`, that sums
the coordinates of the pairs `(0, k)`. -/
noncomputable def firstRow (n : ℕ) : (Pair n → R) →ₗ[R] R :=
  firstSum ∘ₗ emb n

/-- The value of `firstRow` on a basis vector. -/
theorem firstRow_single (n : ℕ) (γ : Pair n) :
    firstRow n (Pi.single γ (1 : R)) = if (γ.1.1 : ℕ) = 0 then 1 else 0 := by
  have h : emb n (Pi.single γ (1 : R)) = single ((γ.1.1 : ℕ), (γ.1.2 : ℕ)) 1 := by
    rw [emb, Fintype.linearCombination_apply_single, one_smul]
  rw [firstRow, LinearMap.comp_apply, h, firstSum_single]

/-- The form `firstRow` is invariant under the matrices of the generators with index
`i ≥ 1`. -/
theorem firstRow_mulVec {n : ℕ} (i : Fin (n - 1)) (hi : 1 ≤ i.val) (x : Pair n → R) :
    firstRow n (genMatrix q t n i *ᵥ x) = firstRow n x := by
  rw [firstRow, LinearMap.comp_apply, LinearMap.comp_apply, ← act_emb, emb_apply, map_sum,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, map_smul, map_smul, firstSum_act q t hi β.2]

end CatLib.LawrenceKrammer

namespace CatLib.BMWAlgebra

open LawrenceKrammer Finset

open scoped Matrix

variable {F : Type*} [Field F] {κ t q l m : Fˣ}

/-- The relation `m = κ + κ⁻¹`, with the inverse. -/
theorem KrammerParams.m_eq (h : KrammerParams κ t q l m) :
    (m : F) = (κ : F) + ((κ⁻¹ : Fˣ) : F) := by
  have h1 := h.m_mul
  have h2 : (κ : F) * ((κ⁻¹ : Fˣ) : F) = 1 := Units.mul_inv κ
  linear_combination ((κ⁻¹ : Fˣ) : F) * h1 - ((m : F) - (κ : F)) * h2

/-- The pair `(0, 1)`, which indexes the first basis vector of the Lawrence–Krammer module on
`n ≥ 2` strands. -/
def firstPair {n : ℕ} (hn : 0 < n - 1) : Pair n :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩

section

variable (h : KrammerParams κ t q l m)
  (hirr : ∀ (n : ℕ) (W : Submodule F (Pair n → F)),
    (∀ i : Fin (n - 1), W ≤ W.comap (Matrix.toLin' (genMatrix (q : F) (t : F) n i))) →
      W = ⊥ ∨ W = ⊤)
  (hδ : delta l m ≠ 0)
  (hsum : ∀ n : ℕ, ∑ j ∈ range (n + 1), (-((κ : F) ^ 2)) ^ j ≠ 0)

include hirr in
/-- Irreducibility of the Lawrence–Krammer module, for the action of the algebra. -/
theorem krammerAction_irreducible (n : ℕ) (W : Submodule F (Pair n → F))
    (hW : ∀ i : Fin (n - 1), ∀ y ∈ W, krammerAction h n (g l m i) y ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine hirr n W fun i y hy => ?_
  have h1 := W.smul_mem ((κ⁻¹ : Fˣ) : F) (hW i y hy)
  rw [krammerAction_g_apply, smul_smul, Units.inv_mul, one_smul] at h1
  rw [Submodule.mem_comap, Matrix.toLin'_apply]
  exact h1

/-- If all crossing generators act by `κ` on `p`, the crossing generators `g 2, g 3, …` act by
`κ` on `e 0 * shiftFamily p`. -/
theorem g_mul_e_zero_mul_shift (n : ℕ) (hn : 0 < n + 1 - 1) (p : CatLib.BMWAlgebra F l m n)
    (hp : ∀ i : Fin (n - 1), (g l m i : CatLib.BMWAlgebra F l m n) * p = (κ : F) • p)
    (i : Fin (n + 1 - 1)) (hi : 2 ≤ i.val) :
    (g l m i : CatLib.BMWAlgebra F l m (n + 1)) * (e l m ⟨0, hn⟩ * shiftFamily l m n p) =
      (κ : F) • (e l m ⟨0, hn⟩ * shiftFamily l m n p) := by
  rw [← mul_assoc, ← e_g_comm' l m ⟨0, hn⟩ i (Or.inl (by simpa using hi)), mul_assoc,
    g_mul_shift l m κ p hp i (by omega), mul_smul_comm]

/-- The form `firstRow` does not vanish at the first basis vector. -/
theorem firstRow_firstPair_ne_zero {n : ℕ} (hn : 0 < n - 1) :
    firstRow n (Pi.single (firstPair hn) (1 : F)) ≠ 0 := by
  rw [firstRow_single]
  simp [firstPair]

/-- The crossing generators `g 1, g 2, …` multiply the form `firstRow` by `κ`. -/
theorem firstRow_krammerAction_g (n : ℕ) (i : Fin (n - 1)) (hi : 1 ≤ i.val) (y : Pair n → F) :
    firstRow n (krammerAction h n (g l m i) y) = (κ : F) * firstRow n y := by
  rw [krammerAction_g_apply, map_smul, smul_eq_mul, firstRow_mulVec _ _ i hi]

include hirr hδ in
/-- One step of the induction: if every crossing generator of the algebra on `n` strands acts
by `κ` on `p`, and the trivial character of `p` is `1`, then the intertwining map from the
Lawrence–Krammer module on `n + 1` strands that sends the first basis vector to
`e 0 * shiftFamily p` is injective, and its range is complemented by the kernel of the orbit map of
the first basis vector. -/
theorem krammerLift_injective_and_isCompl (n : ℕ) (hn : 0 < n + 1 - 1) (p : CatLib.BMWAlgebra F l m n)
    (hp : ∀ i : Fin (n - 1), (g l m i : CatLib.BMWAlgebra F l m n) * p = (κ : F) • p)
    (hχ : character l m κ h.m_eq n p = 1) :
    Function.Injective (krammerLift κ l m (n + 1) (e l m ⟨0, hn⟩ * shiftFamily l m n p)) ∧
      IsCompl (LinearMap.range (krammerLift κ l m (n + 1) (e l m ⟨0, hn⟩ * shiftFamily l m n p)))
        (LinearMap.ker
          (AlgHom.orbitMap (krammerAction h (n + 1)) (Pi.single (firstPair hn) 1))) :=
  exists_summand l m κ h.m_eq hn (krammerAction h (n + 1))
    (krammerAction_irreducible h hirr (n + 1)) (krammerAction_e_ne_zero h hδ (n + 1) ⟨0, hn⟩)
    (Pi.single (firstPair hn) 1)
    (firstRow (n + 1)) (firstRow_firstPair_ne_zero hn) (firstRow_krammerAction_g h (n + 1))
    p hp hχ _ (krammerLift_g h (shiftFamily l m n p) (g_mul_e_zero_mul_shift n hn p hp))
    (krammerLift_single _ _ rfl rfl)

include hirr hδ hsum in
/-- For every number of strands, the Birman–Murakami–Wenzl algebra contains an element on which
every crossing generator acts by `κ` and on which the trivial character is `1`. -/
theorem exists_symmetrizer_all (n : ℕ) :
    ∃ p : CatLib.BMWAlgebra F l m n,
      (∀ i : Fin (n - 1), (g l m i : CatLib.BMWAlgebra F l m n) * p = (κ : F) • p) ∧
        character l m κ h.m_eq n p = 1 := by
  induction n with
  | zero => exact ⟨1, fun i => absurd i.isLt (by omega), map_one _⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨1, fun i => absurd i.isLt (by omega), map_one _⟩
    · have hn : 0 < n + 1 - 1 := by omega
      obtain ⟨p, hp, hχ⟩ := ih
      exact exists_symmetrizer l m κ h.m_eq hn (krammerAction h (n + 1))
        (krammerAction_irreducible h hirr (n + 1))
        (krammerAction_e_ne_zero h hδ (n + 1) ⟨0, hn⟩) (Pi.single (firstPair hn) 1)
        (firstRow (n + 1)) (firstRow_firstPair_ne_zero hn)
        (firstRow_krammerAction_g h (n + 1)) p hp hχ _
        (krammerLift_g h (shiftFamily l m n p) (g_mul_e_zero_mul_shift n hn p hp))
        (krammerLift_single _ _ rfl rfl) (hsum n)

include h hirr hδ hsum in
/-- The Lawrence–Krammer module on `n ≥ 2` strands embeds into the Birman–Murakami–Wenzl
algebra on `n` strands: there is an injective linear map that intertwines the matrix of each
Artin generator `σ i` with left multiplication by `κ⁻¹ g i`, and its range has a complement
that is a left ideal. -/
theorem exists_intertwining_isCompl (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ψ : (Pair n → F) →ₗ[F] CatLib.BMWAlgebra F l m n) (C : Submodule F (CatLib.BMWAlgebra F l m n)),
      Function.Injective ψ ∧
      (∀ (i : Fin (n - 1)) (x : Pair n → F), ψ (genMatrix (q : F) (t : F) n i *ᵥ x) =
        ((κ⁻¹ : Fˣ) : F) • ((g l m i : CatLib.BMWAlgebra F l m n) * ψ x)) ∧
      (∀ b : CatLib.BMWAlgebra F l m n, ∀ c ∈ C, b * c ∈ C) ∧
      IsCompl (LinearMap.range ψ) C := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hn' : 0 < n + 1 - 1 := by omega
  obtain ⟨p, hp, hχ⟩ := exists_symmetrizer_all h hirr hδ hsum n
  obtain ⟨hinj, hcompl⟩ := krammerLift_injective_and_isCompl h hirr hδ n hn' p hp hχ
  refine ⟨_, _, hinj, fun i x => ?_, fun b c hc => AlgHom.mul_mem_ker_orbitMap _ _ b hc, hcompl⟩
  have h1 := krammerLift_g h (shiftFamily l m n p) (g_mul_e_zero_mul_shift n hn' p hp) i x
  rw [krammerAction_g_apply, map_smul] at h1
  rw [← h1, smul_smul, Units.inv_mul, one_smul]

end

end CatLib.BMWAlgebra

/-!
# The Lawrence–Krammer representation as a summand of the Birman–Murakami–Wenzl algebra

This file turns the embedding of the Lawrence–Krammer module into the Birman–Murakami–Wenzl
algebra (`CatLib.BMWAlgebra.exists_intertwining_isCompl`) into a statement on representations of the
braid group: for parameters as in Zinno's theorem over a field with a valuation for which `κ`
is a unit and `t` has positive valuation, the Lawrence–Krammer representation is isomorphic to
a direct summand of the algebra, on which the Artin generator `σ i` acts by left multiplication
by `κ⁻¹ g i` (`LawrenceKrammer.exists_isCompl_equiv_of_valuation`).

The first section holds two general facts on representations of a group `G` generated by a set
`S`: a linear map intertwines two representations as soon as it does so for the elements of
`S`, and a submodule is stable as soon as it is stable under the elements of `S` and their
inverses.
-/

namespace Representation

variable {k G V V' : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid V'] [Module k V']

/-- A linear map that intertwines two representations of a group on a generating set
intertwines them on the whole group. -/
theorem apply_comm_of_closure_eq_top {S : Set G} (hS : Subgroup.closure S = ⊤)
    (ρ : Representation k G V) (ρ' : Representation k G V') (f : V →ₗ[k] V')
    (h : ∀ s ∈ S, ∀ v, f (ρ s v) = ρ' s (f v)) (g : G) (v : V) : f (ρ g v) = ρ' g (f v) := by
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction generalizing v with
  | mem s hs => exact h s hs v
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | inv a _ ha =>
    have h1 : ρ' a⁻¹ (ρ' a (f (ρ a⁻¹ v))) = f (ρ a⁻¹ v) := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [← h1, ← ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]

/-- A submodule that is stable under the elements of a generating set of a group and under
their inverses is stable under the whole group. -/
theorem apply_mem_of_closure_eq_top {S : Set G} (hS : Subgroup.closure S = ⊤)
    (ρ : Representation k G V) (N : Submodule k V) (h : ∀ s ∈ S, ∀ v ∈ N, ρ s v ∈ N)
    (h' : ∀ s ∈ S, ∀ v ∈ N, ρ s⁻¹ v ∈ N) (g : G) {v : V} (hv : v ∈ N) : ρ g v ∈ N := by
  have key : ∀ g : G, (∀ v ∈ N, ρ g v ∈ N) ∧ ∀ v ∈ N, ρ g⁻¹ v ∈ N := by
    intro g
    have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact ⟨h s hs, h' s hs⟩
    | one => simp
    | mul a b _ _ ha hb =>
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rw [map_mul, Module.End.mul_apply]
        exact ha.1 _ (hb.1 v hv)
      · rw [mul_inv_rev, map_mul, Module.End.mul_apply]
        exact hb.2 _ (ha.2 v hv)
    | inv a _ ha => exact ⟨ha.2, by simpa using ha.1⟩
  exact (key g).1 v hv

end Representation

namespace CatLib.LawrenceKrammer

open scoped Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- The matrices of the Lawrence–Krammer representation act on the coordinate vectors: there is
a representation of the braid group in which each braid `b` acts by its matrix `rep q t n b`. -/
theorem exists_representation_mulVec (q t : Fˣ) (n : ℕ) :
    ∃ ρL : Representation F (CatLib.ArtinBraid.GroupOn n) (Pair n → F),
      ∀ b v, ρL b v = (rep q t n b : Matrix (Pair n) (Pair n) F) *ᵥ v :=
  ⟨{ toFun := fun b => Matrix.mulVecLin (rep q t n b : Matrix (Pair n) (Pair n) F)
     map_one' := by
       rw [map_one, Units.val_one, Matrix.mulVecLin_one]
       rfl
     map_mul' := fun a b => by
       rw [map_mul, Units.val_mul, Matrix.mulVecLin_mul]
       rfl }, fun _ _ => rfl⟩

/-- The braid group acts on the Birman–Murakami–Wenzl algebra by left multiplication: for a
unit `c` of the field there is a representation in which each Artin generator `σ i` acts by
left multiplication by `c • g i`. It is the product of the character `σ i ↦ c` and of left
multiplication through the homomorphism `σ i ↦ g i` to the units of the algebra. -/
theorem exists_representation_smul_g (l m c : Fˣ) (n : ℕ) :
    ∃ ρC : Representation F (CatLib.ArtinBraid.GroupOn n) (CatLib.BMWAlgebra F l m n),
      ∀ i x, ρC (CatLib.ArtinBraid.GroupOn.σ i) x =
        (c : F) • ((CatLib.BMWAlgebra.g l m i : CatLib.BMWAlgebra F l m n) * x) := by
  let φ := CatLib.BMWAlgebra.braid l m n
  let χ := (zpowersHom _ c).comp (CatLib.ArtinBraid.writhe n)
  refine ⟨{ toFun := fun b => ((χ b : Fˣ) : F) •
              LinearMap.mulLeft F ((φ b : (CatLib.BMWAlgebra F l m n)ˣ) : CatLib.BMWAlgebra F l m n)
            map_one' := ?_
            map_mul' := fun a b => ?_ }, fun i x => ?_⟩
  · ext x
    simp
  · ext x
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, LinearMap.mulLeft_apply,
      Module.End.mul_apply, mul_smul_comm, mul_assoc, mul_smul]
    rw [smul_comm]
  · change ((χ (CatLib.ArtinBraid.generator n i) : Fˣ) : F) •
      ((φ (CatLib.ArtinBraid.generator n i) : CatLib.BMWAlgebra F l m n) * x) = _
    simp [φ, χ, CatLib.ArtinBraid.writhe_generator]

/-- Packaging of a summand of the Birman–Murakami–Wenzl algebra as a summand of
representations of the braid group. Let the Artin generator `σ i` act on the coordinate vectors
by a matrix `M i`, and on the algebra by left multiplication by `c • g i`, with `c ≠ 0`. An
injective linear map `ψ` that intertwines these actions of the generators, together with a left
ideal that is a complement of its range, exhibits the first representation as a direct summand
of the second. -/
theorem exists_isCompl_equiv_of_intertwining {l m : Fˣ} {c : F} (hc : c ≠ 0)
    (ρL : Representation F (CatLib.ArtinBraid.GroupOn n) (Pair n → F))
    (M : Fin (n - 1) → Matrix (Pair n) (Pair n) F)
    (hρL : ∀ i v, ρL (CatLib.ArtinBraid.GroupOn.σ i) v = M i *ᵥ v)
    (ρC : Representation F (CatLib.ArtinBraid.GroupOn n) (CatLib.BMWAlgebra F l m n))
    (hρC : ∀ i x, ρC (CatLib.ArtinBraid.GroupOn.σ i) x =
      c • ((CatLib.BMWAlgebra.g l m i : CatLib.BMWAlgebra F l m n) * x))
    (ψ : (Pair n → F) →ₗ[F] CatLib.BMWAlgebra F l m n) (hinj : Function.Injective ψ)
    (hψ : ∀ i x, ψ (M i *ᵥ x) = c • ((CatLib.BMWAlgebra.g l m i : CatLib.BMWAlgebra F l m n) * ψ x))
    (C : Submodule F (CatLib.BMWAlgebra F l m n)) (hC : ∀ (a : CatLib.BMWAlgebra F l m n), ∀ x ∈ C, a * x ∈ C)
    (hcompl : IsCompl (LinearMap.range ψ) C) :
    ∃ W W' : Subrepresentation ρC, IsCompl W W' ∧ Nonempty (ρL.Equiv W.toRepresentation) := by
  have hcomm : ∀ b v, ψ (ρL b v) = ρC b (ψ v) :=
    Representation.apply_comm_of_closure_eq_top (CatLib.ArtinBraid.GroupOn.closure_range_σ n) ρL ρC ψ (by
      rintro _ ⟨i, rfl⟩ v
      rw [hρL, hψ, hρC])
  have hinv : ∀ i x, ρC (CatLib.ArtinBraid.GroupOn.σ i)⁻¹ x =
      c⁻¹ • ((((CatLib.BMWAlgebra.g l m i)⁻¹ : (CatLib.BMWAlgebra F l m n)ˣ) : CatLib.BMWAlgebra F l m n) * x) := by
    intro i x
    have h1 : ρC (CatLib.ArtinBraid.GroupOn.σ i) (c⁻¹ •
        ((((CatLib.BMWAlgebra.g l m i)⁻¹ : (CatLib.BMWAlgebra F l m n)ˣ) : CatLib.BMWAlgebra F l m n) * x)) = x := by
      rw [hρC, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul, Units.mul_inv_cancel_left]
    conv_lhs => rw [← h1]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  refine ⟨⟨LinearMap.range ψ, ?_⟩, ⟨C, ?_⟩, ?_, ⟨Representation.Equiv.mk
    (LinearEquiv.ofInjective ψ hinj) fun b => ?_⟩⟩
  · rintro b _ ⟨v, rfl⟩
    exact ⟨ρL b v, hcomm b v⟩
  · intro b v hv
    refine Representation.apply_mem_of_closure_eq_top (CatLib.ArtinBraid.GroupOn.closure_range_σ n) ρC C
      ?_ ?_ b hv
    · rintro _ ⟨i, rfl⟩ v hv
      rw [hρC]
      exact C.smul_mem _ (hC _ v hv)
    · rintro _ ⟨i, rfl⟩ v hv
      rw [hinv]
      exact C.smul_mem _ (hC _ v hv)
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    exact ⟨Subrepresentation.toSubmodule_injective hcompl.inf_eq_bot,
      Subrepresentation.toSubmodule_injective hcompl.sup_eq_top⟩
  · exact LinearMap.ext fun v => Subtype.ext (hcomm b v)

/-- Let `F` be a field with a valuation for which `κ` is a unit and `t` has positive valuation,
let the parameters `κ`, `t`, `q`, `l`, `m` be related as in Zinno's theorem, and suppose that
no sum `1 - κ² + κ⁴ - ⋯ ± κ^{2k}` vanishes. Then, for `n ≥ 2`, the Lawrence–Krammer
representation of the braid group on `n` strands is isomorphic to a direct summand of the
Birman–Murakami–Wenzl algebra on `n` strands, on which each Artin generator `σ i` acts by left
multiplication by `κ⁻¹ g i`. -/
theorem exists_isCompl_equiv_of_valuation (A : ValuationSubring F) {κ t q l m : Fˣ}
    (h : CatLib.BMWAlgebra.KrammerParams κ t q l m) (hκ : A.valuation (κ : F) = 1)
    (ht : A.valuation (t : F) < 1)
    (hsum : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (-((κ : F) ^ 2)) ^ j ≠ 0) (hn : 2 ≤ n)
    (ρL : Representation F (CatLib.ArtinBraid.GroupOn n) (Pair n → F))
    (hρL : ∀ b v, ρL b v = (rep q t n b : Matrix (Pair n) (Pair n) F) *ᵥ v)
    (ρC : Representation F (CatLib.ArtinBraid.GroupOn n) (CatLib.BMWAlgebra F l m n))
    (hρC : ∀ i x, ρC (CatLib.ArtinBraid.GroupOn.σ i) x =
      ((κ⁻¹ : Fˣ) : F) • ((CatLib.BMWAlgebra.g l m i : CatLib.BMWAlgebra F l m n) * x)) :
    ∃ W W' : Subrepresentation ρC, IsCompl W W' ∧ Nonempty (ρL.Equiv W.toRepresentation) := by
  have hq : A.valuation (q : F) = 1 := by
    have h1 := congrArg A.valuation h.q_mul
    rwa [map_mul, map_pow, hκ, one_pow, mul_one, Valuation.map_neg, map_one] at h1
  have hδ : CatLib.BMWAlgebra.delta l m ≠ 0 := by
    intro h0
    have h1 := h.delta_mul
    rw [h0, zero_mul, eq_comm, neg_eq_zero] at h1
    have h2 : ∀ k : ℕ, A.valuation ((t : F) + (κ : F) ^ k) = 1 := by
      intro k
      have h3 : A.valuation (t : F) < A.valuation ((κ : F) ^ k) := by
        rwa [map_pow, hκ, one_pow]
      rw [A.valuation.map_add_eq_of_lt_right h3, map_pow, hκ, one_pow]
    have h4 := congrArg A.valuation h1
    rw [map_mul, h2, h2, map_zero, mul_one] at h4
    exact one_ne_zero h4
  obtain ⟨ψ, C, hinj, hψ, hC, hcompl⟩ := CatLib.BMWAlgebra.exists_intertwining_isCompl h
    (fun k W hW => eq_bot_or_eq_top_of_forall_le_comap A hq ht t.ne_zero W hW) hδ hsum n hn
  exact exists_isCompl_equiv_of_intertwining (Units.ne_zero κ⁻¹) ρL
    (fun i => genMatrix (q : F) (t : F) n i) (fun i v => by rw [hρL, rep_σ_val]) ρC hρC ψ hinj hψ
    C hC hcompl

end CatLib.LawrenceKrammer

/-!
# The Lawrence–Krammer representation is a summand of the Birman–Murakami–Wenzl algebra: proof

Zinno's theorem is deduced from its two halves over a field with a suitable valuation:
irreducibility (`LawrenceKrammer.isIrreducible_fractionRing`) and the direct summand
(`LawrenceKrammer.exists_isCompl_equiv_of_valuation`). This file checks the hypotheses of the
latter in the field `ℚ(κ, t)`, and that the units of the statement exist.
-/

namespace CatLib.LawrenceKrammer

/-- A polynomial in `κ` and `t` that does not vanish at some rational point is not zero in the
field of fractions of `ℚ[κ, t]`. -/
theorem algebraMap_ne_zero_of_eval_ne_zero {F : Type*} [Field F]
    [Algebra (MvPolynomial (Fin 2) ℚ) F] [IsFractionRing (MvPolynomial (Fin 2) ℚ) F]
    (p : MvPolynomial (Fin 2) ℚ) (x : Fin 2 → ℚ) (h : MvPolynomial.eval x p ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) F p ≠ 0 := by
  intro h0
  have h1 : p = 0 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F (by rw [h0, map_zero])
  rw [h1, map_zero] at h
  exact h rfl

/-- In the field of fractions of `ℚ[κ, t]`, no sum `1 - κ² + κ⁴ - ⋯ ± κ^{2k}` vanishes. -/
theorem sum_neg_sq_pow_ne_zero {F : Type*} [Field F] [Algebra (MvPolynomial (Fin 2) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (-(algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0) ^ 2)) ^ j ≠ 0 := by
  have h1 : ∑ j ∈ Finset.range (k + 1),
      (-(algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0) ^ 2)) ^ j =
      algebraMap (MvPolynomial (Fin 2) ℚ) F
        (∑ j ∈ Finset.range (k + 1), (-(MvPolynomial.X 0 ^ 2)) ^ j) := by
    simp only [map_sum, map_pow, map_neg]
  rw [h1]
  refine algebraMap_ne_zero_of_eval_ne_zero _ 0 ?_
  rw [Finset.sum_range_succ']
  simp

/-- In the field of fractions of `ℚ[κ, t]`, the elements `κ`, `t` and `κ + κ⁻¹` are units. -/
theorem exists_units_fractionRing {F : Type*} [Field F] [Algebra (MvPolynomial (Fin 2) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] :
    ∃ κ t m : Fˣ, (κ : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0) ∧
      (t : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1) ∧
      (m : F) = (κ : F) + (κ⁻¹ : Fˣ) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Fˣ, (κ : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0) :=
    ⟨Units.mk0 _ (algebraMap_ne_zero_of_eval_ne_zero _ 1 (by simp)), rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fˣ, (t : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1) :=
    ⟨Units.mk0 _ (algebraMap_ne_zero_of_eval_ne_zero _ 1 (by simp)), rfl⟩
  have hm : (κ : F) + (κ⁻¹ : Fˣ) ≠ 0 := by
    intro h
    have h1 : algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0 ^ 2 + 1) ≠ 0 :=
      algebraMap_ne_zero_of_eval_ne_zero _ 0 (by simp)
    apply h1
    rw [map_add, map_pow, map_one, ← hκ, sq, ← Units.inv_mul κ, ← add_mul, h, zero_mul]
  exact ⟨κ, t, Units.mk0 _ hm, hκ, ht, rfl⟩

/-- **Zinno's theorem.**

Route: the published proof (Zinno, Sections 3 to 5) cites the structure theory of the
Birman–Murakami–Wenzl algebra: Wenzl's theorem that it is semisimple with the Bratteli diagram of
the Brauer algebra, the dimension count of Theorem 1, the one-dimensional representation `v` of the
algebra on `n - 2` strands, Lemmas 1 and 2 and the formulas A to D for the vectors `T_{ij}`, and
Theorem 2 (after a proposition of Wenzl on minimal idempotents) to locate their span among the
simple summands; irreducibility is read off from there. Departure: none of the structure theory is
used. Irreducibility is proved directly, `LawrenceKrammer.eq_bot_or_eq_top_of_mulVec_mem`: the
cup–cap matrix of `(σ_i - 1)(σ_i + q)` has rank one, and a stable subspace on which it vanishes is
zero by reduction to `t = 0`, for a valuation with `κ ↦ 1`, `t ↦ 0`
(`LawrenceKrammer.exists_valuationSubring_fractionRing`). For the summand, the relations of the
algebra are verified on the Lawrence–Krammer matrices (`CatLib.BMWAlgebra.krammerAction`), in place of
Theorem 3; the formulas A to D become the universal property `CatLib.BMWAlgebra.krammerLift_g`, which
gives a map from the module to the algebra with `v_{0,1} ↦ e 0 * shiftFamily p`; here `p` plays the role
of `v`, and is constructed by induction on the number of strands together with the summand
(`CatLib.BMWAlgebra.exists_symmetrizer`, `CatLib.BMWAlgebra.exists_intertwining_isCompl`); the complement of the
image is the kernel of an orbit map, by Schur's lemma
(`AlgHom.injective_and_isCompl_of_irreducible`); the passage from the generators to all braids is
`LawrenceKrammer.exists_isCompl_equiv_of_intertwining`. The units `κ`, `t`, `m` exist because `κ`,
`t` and `κ² + 1` are non-zero polynomials (`LawrenceKrammer.exists_units_fractionRing`); the two
representations exist by `LawrenceKrammer.exists_representation_mulVec` and
`LawrenceKrammer.exists_representation_smul_g`. -/
theorem isIrreducible_and_summand_bmw (n : ℕ) (hn : 2 ≤ n) :
    ∃ κ t m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ,
      (κ : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 0) ∧
      (t : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 1) ∧
      (m : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        (κ : FractionRing (MvPolynomial (Fin 2) ℚ)) +
          (κ⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) ∧
      ∃ (ρL : Representation (FractionRing (MvPolynomial (Fin 2) ℚ)) (CatLib.ArtinBraid.GroupOn n)
          ({p : Fin n × Fin n // p.1 < p.2} → FractionRing (MvPolynomial (Fin 2) ℚ)))
        (ρC : Representation (FractionRing (MvPolynomial (Fin 2) ℚ)) (CatLib.ArtinBraid.GroupOn n)
          (CatLib.BMWAlgebra (FractionRing (MvPolynomial (Fin 2) ℚ)) (-(κ ^ 3 / t)) m n)),
        (∀ b v, ρL b v =
          (rep (-(κ ^ 2)⁻¹) t n b : Matrix _ _ (FractionRing (MvPolynomial (Fin 2) ℚ))).mulVec
            v) ∧
        (∀ i x, ρC (CatLib.ArtinBraid.GroupOn.σ i) x =
          ((κ⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
              FractionRing (MvPolynomial (Fin 2) ℚ)) •
            ((CatLib.BMWAlgebra.g (-(κ ^ 3 / t)) m i : CatLib.BMWAlgebra _ (-(κ ^ 3 / t)) m n) * x)) ∧
        ρL.IsIrreducible ∧
        ∃ W W' : Subrepresentation ρC,
          IsCompl W W' ∧ Nonempty (ρL.Equiv W.toRepresentation) := by
  obtain ⟨κ, t, m, hκ, ht, hm⟩ :=
    exists_units_fractionRing (F := FractionRing (MvPolynomial (Fin 2) ℚ))
  obtain ⟨ρL, hρL⟩ := exists_representation_mulVec (-(κ ^ 2)⁻¹) t n
  obtain ⟨ρC, hρC⟩ := exists_representation_smul_g (-(κ ^ 3 / t)) m κ⁻¹ n
  refine ⟨κ, t, m, hκ, ht, hm, ρL, ρC, hρL, hρC,
    isIrreducible_fractionRing κ t hκ ht hn ρL hρL, ?_⟩
  obtain ⟨A, h1, h2⟩ :=
    exists_valuationSubring_fractionRing (F := FractionRing (MvPolynomial (Fin 2) ℚ))
  have hpar : CatLib.BMWAlgebra.KrammerParams κ t (-(κ ^ 2)⁻¹) (-(κ ^ 3 / t)) m := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, neg_mul,
        inv_mul_cancel₀ (pow_ne_zero 2 κ.ne_zero)]
    · rw [Units.val_neg, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, neg_mul,
        div_mul_cancel₀ _ t.ne_zero]
    · rw [hm, add_mul, Units.inv_mul, sq]
  refine exists_isCompl_equiv_of_valuation A hpar (by rwa [hκ]) (by rwa [ht]) (fun k => ?_) hn
    ρL hρL ρC hρC
  rw [hκ]
  exact sum_neg_sq_pow_ne_zero k

end CatLib.LawrenceKrammer
