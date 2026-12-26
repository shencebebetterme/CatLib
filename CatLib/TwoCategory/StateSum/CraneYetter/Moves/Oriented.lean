/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.StateSum.CraneYetter.Moves.Pseudo
public import CatLib.TwoCategory.StateSum.CraneYetter.Moves.Starring
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Fin.Basic

@[expose] public section
/-! # Signed 4-simplices as oriented tuples -/

namespace CatLib.FusionCategory.Pachner

open Bistellar

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- The sign of the permutation that lists the vertices of a tuple in increasing order. -/
def tupleSign (t : Fin n → V) : ℤˣ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, if t i < t j then 1 else -1

/-- Permuting a tuple multiplies its sign by the sign of the permutation. -/
theorem tupleSign_comp {t : Fin n → V} (ht : Function.Injective t) (e : Equiv.Perm (Fin n)) :
    tupleSign (t ∘ e) = Equiv.Perm.sign e * tupleSign t := by
  let f : Fin n → Fin n → ℤ := fun i j => if t i < t j then 1 else if t j < t i then -1 else 0
  have hf : ∀ i j, f i j = -f j i := fun i j => by
    rcases lt_trichotomy (t i) (t j) with h | h | h <;> simp [f, h, h.not_gt]
  have off : ∀ i j, i ≠ j → ((if t i < t j then 1 else -1 : ℤˣ) : ℤ) = f i j := fun i j hij => by
    rcases (ht.ne hij).lt_or_gt with h | h <;> simp [f, h, h.not_gt]
  have key := e.prod_Ioi_comp_eq_sign_mul_prod hf
  refine Units.ext ?_
  simp only [tupleSign, Units.coe_prod, Units.val_mul, Function.comp_apply]
  refine Eq.trans ?_ (key.trans ?_)
  · exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj =>
      off _ _ (e.injective.ne (Finset.mem_Ioi.1 hj).ne)
  · exact congrArg _ (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj =>
      (off _ _ (Finset.mem_Ioi.1 hj).ne).symm)

/-- The sign of a tuple with one more vertex in front. -/
theorem tupleSign_cons {s : Fin n → V} (hs : Function.Injective s) {v : V}
    (hv : v ∉ Finset.univ.image s) :
    tupleSign (Fin.cons v s : Fin (n + 1) → V) =
      (-1) ^ position (insert v (Finset.univ.image s)) v * tupleSign s := by
  simp only [tupleSign, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, Fin.cons_zero,
    Fin.cons_succ]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, position,
    Finset.filter_insert, ite_eq_right (lt_irrefl v), Finset.filter_image,
    Finset.card_image_of_injective _ hs]
  refine congrArg (fun m => (-1 : ℤˣ) ^ m) (congrArg Finset.card (Finset.filter_congr
    fun j _ => ?_))
  exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h)
    fun e => hv (e ▸ Finset.mem_image_of_mem s (Finset.mem_univ j)), fun h => h.not_gt⟩

/-- Two injective tuples with the same vertices differ by a permutation. -/
theorem exists_comp_eq {t g : Fin n → V} (ht : Function.Injective t)
    (h : Finset.univ.image t = Finset.univ.image g) : ∃ e : Equiv.Perm (Fin n), g ∘ e = t := by
  have hmem : ∀ i, ∃ j, g j = t i := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
    exact ⟨j, hj⟩
  choose e he using hmem
  have hinj : Function.Injective e := fun i k hik => ht (by rw [← he i, ← he k, hik])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj), funext he⟩

variable {F : Finset (Finset V)} {σ : Finset V → ℤˣ}

/-- The vertices of a permuted tuple. -/
theorem image_comp_perm (t : Fin n → V) (e : Equiv.Perm (Fin n)) :
    Finset.univ.image (t ∘ e) = Finset.univ.image t := by
  rw [← Finset.image_image, Finset.image_univ_equiv]

namespace IsPseudoFacets

variable (hF : IsPseudoFacets F)
include hF

/-- A signed move keeps the signs coherent. -/
theorem coherent_signedMove {F' : Finset (Finset V)} {σ' : Finset V → ℤˣ} (hσ : IsCoherent F σ)
    (h : SignedMove (F, σ) (F', σ')) : IsCoherent F' σ' := by
  obtain ⟨A, B, hm, -, hF', hsame, c, hB, hA⟩ := h
  dsimp only at hm hF' hsame hB hA
  subst hF'
  set U := A ∪ B with hU
  have hU6 : U.card = 6 := hm.card_eq
  -- the sign that a face of the 5-simplex induces
  have hpos : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (-1 : ℤˣ) ^ position (U.erase x) y *
      (-1) ^ position (U.erase y) x = -((-1) ^ position U x * (-1) ^ position U y) := by
    intro x hx y hy hxy
    have e₁ := position_erase_add (a := y) hx
    have e₂ := position_erase_add (a := x) hy
    rw [← e₁, ← e₂, pow_add, pow_add]
    rcases hxy.lt_or_gt with h | h <;> simp [h, h.not_gt] <;>
      simp [mul_comm]
  have flip5 := (hF.flip hm).card_eq
  intro τ a b ha hb hab haF hbF
  have hτc : τ.card = 4 := by
    have := flip5 _ haF
    rw [Finset.card_insert_of_notMem ha] at this
    omega
  -- facets of the new family inside `U`
  have inU : ∀ x, x ∉ τ → insert x τ ∈ Bistellar.flip F A B → insert x τ ⊆ U →
      ∃ p ∈ A, insert x τ = U.erase p ∧ x ∈ U ∧ σ' (insert x τ) = -(c * (-1) ^ position U p) := by
    intro x hx hxF hxU
    obtain ⟨p, hpU, hpx⟩ : ∃ p ∈ U, p ∉ insert x τ := Finset.not_subset.1 fun h => by
      have := Finset.card_le_card h
      rw [flip5 _ hxF, hU6] at this
      omega
    have he : insert x τ = U.erase p := Finset.eq_of_subset_of_card_le
      (fun y hy => Finset.mem_erase.2 ⟨fun e => hpx (e ▸ hy), hxU hy⟩)
      (by rw [Finset.card_erase_of_mem hpU, hU6, flip5 _ hxF])
    have hpA : p ∈ A := by
      by_contra hpA
      rcases mem_flip.1 hxF with ⟨-, hno⟩ | hn
      · exact hno (mem_omitting.2 ⟨p, (Finset.mem_union.1 hpU).resolve_left hpA, he.symm⟩)
      · obtain ⟨q, hq, hq'⟩ := mem_omitting.1 hn
        rw [Finset.union_comm B A, ← hU, he] at hq'
        exact hpA (erase_injOn U (Finset.mem_union_left _ hq) hpU hq' ▸ hq)
    exact ⟨p, hpA, he, hxU (Finset.mem_insert_self x τ), he ▸ hA p hpA⟩
  -- a facet of the new family outside `U`
  have outU : ∀ x, x ∉ τ → insert x τ ∈ Bistellar.flip F A B → ¬ insert x τ ⊆ U →
      insert x τ ∈ F ∧ σ' (insert x τ) = σ (insert x τ) := by
    intro x hx hxF hxU
    rcases mem_flip.1 hxF with ⟨hxF, hno⟩ | hn
    · exact ⟨hxF, hsame _ hxF hno⟩
    · obtain ⟨q, -, hq⟩ := mem_omitting.1 hn
      exact absurd (hq ▸ (Finset.erase_subset q _).trans (Finset.union_comm B A ▸ le_rfl)) hxU
  by_cases haU : insert a τ ⊆ U <;> by_cases hbU : insert b τ ⊆ U
  · obtain ⟨p, hp, hpe, haU', hpσ⟩ := inU a ha haF haU
    obtain ⟨q, hq, hqe, hbU', hqσ⟩ := inU b hb hbF hbU
    have hpb : p = b := by
      by_contra h
      have : b ∈ U.erase p := Finset.mem_erase.2 ⟨Ne.symm h, hbU'⟩
      rw [← hpe, Finset.mem_insert] at this
      exact this.elim (fun e => hab e.symm) hb
    have hqa : q = a := by
      by_contra h
      have : a ∈ U.erase q := Finset.mem_erase.2 ⟨Ne.symm h, haU'⟩
      rw [← hqe, Finset.mem_insert] at this
      exact this.elim hab ha
    subst hpb hqa
    have h₁ := hpos q haU' p hbU' hab
    rw [faceSign, faceSign, hpσ, hqσ, hpe, hqe]
    exact (by decide : ∀ c x y P Q : ℤˣ, P * Q = -(x * y) →
      -(c * y) * Q = -(-(c * x) * P)) c _ _ _ _ h₁
  · obtain ⟨p, hp, hpe, haU', hpσ⟩ := inU a ha haF haU
    obtain ⟨hbF', hbσ⟩ := outU b hb hbF hbU
    have hpτ : p ∉ τ := fun h => Finset.notMem_erase p U (hpe ▸ Finset.mem_insert_of_mem h)
    have hpU : p ∈ U := Finset.mem_union_left _ hp
    have hpa : p ≠ a := fun e => Finset.notMem_erase p U (by
      rw [← hpe, e]; exact Finset.mem_insert_self a τ)
    have hpb : p ≠ b := fun e => hbU (Finset.insert_subset (e ▸ hpU)
      ((Finset.subset_insert a τ).trans haU))
    have hpτU : insert p τ = U.erase a := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Finset.mem_erase.2 ⟨hpa, hpU⟩
        · exact Finset.mem_erase.2 ⟨fun e => ha (e ▸ hy), haU (Finset.mem_insert_of_mem hy)⟩
      · rw [Finset.card_erase_of_mem haU', hU6, Finset.card_insert_of_notMem hpτ, hτc]
    -- `a` is omitted by a removed 4-simplex, as there are two at `τ` only
    have haB : a ∈ B := by
      refine (Finset.mem_union.1 haU').resolve_left fun haA => ?_
      have hsub : ({insert a τ, insert b τ, insert p τ} : Finset (Finset V)) ⊆
          (Bistellar.flip F A B).filter fun g => τ ⊆ g := by
        have : insert p τ ∈ Bistellar.flip F A B := hpτU ▸ mem_flip.2 (Or.inr
          (mem_omitting.2 ⟨a, haA, by rw [Finset.union_comm B A]⟩))
        simp [Finset.insert_subset_iff, haF, hbF, this]
      have h3 := Finset.card_le_card hsub
      rw [(hF.flip hm).tetrahedron τ hτc _ haF (Finset.subset_insert _ _),
        Finset.card_eq_three.2 ⟨_, _, _, fun e => hab ((Finset.insert_inj ha).1 e), fun e =>
            hpa ((Finset.insert_inj ha).1 e).symm,
          fun e => hpb ((Finset.insert_inj hb).1 e).symm, rfl⟩] at h3
      omega
    have h₁ := hpos p hpU a haU' hpa
    have h₂ := hσ τ p b hpτ hb hpb (hpτU ▸ hm.mem a haB) hbF'
    rw [faceSign, faceSign, hpτU, hB a haB] at h₂
    rw [faceSign, faceSign, hpσ, hbσ, hpe]
    exact (by decide : ∀ c x y P Q s t : ℤˣ, P * Q = -(x * y) → c * y * Q = -(s * t) →
      -(c * x) * P = -(s * t)) c _ _ _ _ _ _ h₁ h₂
  · obtain ⟨p, hp, hpe, hbU', hpσ⟩ := inU b hb hbF hbU
    obtain ⟨haF', haσ⟩ := outU a ha haF haU
    have hpτ : p ∉ τ := fun h => Finset.notMem_erase p U (hpe ▸ Finset.mem_insert_of_mem h)
    have hpU : p ∈ U := Finset.mem_union_left _ hp
    have hpb : p ≠ b := fun e => Finset.notMem_erase p U (by
      rw [← hpe, e]; exact Finset.mem_insert_self b τ)
    have hpa : p ≠ a := fun e => haU (Finset.insert_subset (e ▸ hpU)
      ((Finset.subset_insert b τ).trans hbU))
    have hpτU : insert p τ = U.erase b := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Finset.mem_erase.2 ⟨hpb, hpU⟩
        · exact Finset.mem_erase.2 ⟨fun e => hb (e ▸ hy), hbU (Finset.mem_insert_of_mem hy)⟩
      · rw [Finset.card_erase_of_mem hbU', hU6, Finset.card_insert_of_notMem hpτ, hτc]
    have hbB : b ∈ B := by
      refine (Finset.mem_union.1 hbU').resolve_left fun hbA => ?_
      have hsub : ({insert a τ, insert b τ, insert p τ} : Finset (Finset V)) ⊆
          (Bistellar.flip F A B).filter fun g => τ ⊆ g := by
        have : insert p τ ∈ Bistellar.flip F A B := hpτU ▸ mem_flip.2 (Or.inr
          (mem_omitting.2 ⟨b, hbA, by rw [Finset.union_comm B A]⟩))
        simp [Finset.insert_subset_iff, haF, hbF, this]
      have h3 := Finset.card_le_card hsub
      rw [(hF.flip hm).tetrahedron τ hτc _ haF (Finset.subset_insert _ _),
        Finset.card_eq_three.2 ⟨_, _, _, fun e => hab ((Finset.insert_inj ha).1 e), fun e =>
            hpa ((Finset.insert_inj ha).1 e).symm,
          fun e => hpb ((Finset.insert_inj hb).1 e).symm, rfl⟩] at h3
      omega
    have h₁ := hpos p hpU b hbU' hpb
    have h₂ := hσ τ p a hpτ ha hpa (hpτU ▸ hm.mem b hbB) haF'
    rw [faceSign, faceSign, hpτU, hB b hbB] at h₂
    rw [faceSign, faceSign, hpσ, haσ, hpe]
    exact (by decide : ∀ c x y P Q s t : ℤˣ, P * Q = -(x * y) → c * y * Q = -(s * t) →
      s * t = -(-(c * x) * P)) c _ _ _ _ _ _ h₁ h₂
  · obtain ⟨haF', haσ⟩ := outU a ha haF haU
    obtain ⟨hbF', hbσ⟩ := outU b hb hbF hbU
    have := hσ τ a b ha hb hab haF' hbF'
    rwa [faceSign, faceSign, haσ, hbσ]

end IsPseudoFacets

end CatLib.FusionCategory.Pachner
