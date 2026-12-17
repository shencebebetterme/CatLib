/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:39:28 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantWeight
public import CatLib.RepresentationTheory.Projective.MinimalPairing
public import CatLib.GroupTheory.CoprimeInertia

/-! # Orthogonal complements of fully ramified central sections

For B/A central in K/A, the invariant weight turns commutators into
a pairing K × B → kˣ. Let C be its left kernel. Full ramification over B/A
means that B ∩ C = A. Dedekind independence bounds the index [K : C]
by [B : A], proving that BC = K over any field.
-/

@[expose] public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B K : Subgroup E} {χ : E → kˣ}

section Pairing

variable (w : InvariantWeight G A χ) (kg : K ≤ G) (bg : B ≤ G) (cent : ⁅K,B⁆ ≤ A)

/-- The commutator pairing, viewed as a homomorphism into the
linear characters of the second group. -/
def weightPairing : K →* (B →* kˣ) where
  toFun x :=
    { toFun b := χ ⁅x.val, b.val⁆
      map_one' := by rw [Subgroup.coe_one, commutatorElement_one_right, w.one]
      map_mul' b c := by
        have xb := cent (commutator_mem_commutator x.property b.property)
        have xc := cent (commutator_mem_commutator x.property c.property)
        have h : ⁅x.val, b.val * c.val⁆ = ⁅x.val, b.val⁆ * conj b.val ⁅x.val, c.val⁆ := by
          rw [commutatorElement_mul_right_eq_mul_conj, conj_apply]
          simp only [mul_assoc]
        rw [Subgroup.coe_mul, h, w.mul xb (w.conj_mem (bg b.property) xc),
          w.invariant (bg b.property) xc] }
  map_one' := by
    apply MonoidHom.ext
    intro b
    change χ ⁅(1 : E), b.val⁆ = 1
    rw [commutatorElement_one_left, w.one]
  map_mul' x y := by
    apply MonoidHom.ext
    intro b
    have xb := cent (commutator_mem_commutator x.property b.property)
    have yb := cent (commutator_mem_commutator y.property b.property)
    change χ ⁅x.val * y.val, b.val⁆ = χ ⁅x.val, b.val⁆ * χ ⁅y.val, b.val⁆
    rw [commutatorElement_mul_left_eq_conj_mul]
    change χ (conj x.val ⁅y.val, b.val⁆ * ⁅x.val, b.val⁆) = _
    rw [w.mul (w.conj_mem (kg x.property) yb) xb, w.invariant (kg x.property) yb, mul_comm]

/-- The subgroup of K orthogonal to B under the commutator pairing. -/
def orthogonal : Subgroup E :=
  (w.weightPairing kg bg cent).ker.map K.subtype

theorem mem_orthogonal {x : E} :
    x ∈ w.orthogonal kg bg cent ↔ x ∈ K ∧ ∀ b ∈ B, χ ⁅x,b⁆ = 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, fun b hb => DFunLike.congr_fun (MonoidHom.mem_ker.mp hy) ⟨b, hb⟩⟩
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
    exact MonoidHom.ext fun b => h b b.property

theorem normalizes_orthogonal (nb : G ≤ normalizer (B : Set E))
    (nk : G ≤ normalizer (K : Set E)) :
    G ≤ normalizer (w.orthogonal kg bg cent : Set E) := by
  apply le_normalizer_iff.mpr
  intro g hg x hx
  obtain ⟨hx, h⟩ := (w.mem_orthogonal kg bg cent).mp hx
  refine (w.mem_orthogonal kg bg cent).mpr
    ⟨(mem_normalizer_iff.mp (nk hg) x).mp hx, fun b hb => ?_⟩
  have mem : conj g⁻¹ b ∈ B := (mem_normalizer_iff.mp (nb (G.inv_mem hg)) b).mp hb
  have eq := w.invariant hg (cent (commutator_mem_commutator hx mem))
  rw [map_commutatorElement, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at eq
  exact eq.trans (h _ mem)

/-- Independence of the characters of B coming from K bounds the
index of the orthogonal subgroup. -/
theorem orthogonal_index_le [Finite E] :
    (w.orthogonal kg bg cent).relIndex K ≤ A.relIndex B := by
  let f := w.weightPairing kg bg cent
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  rw [orthogonal, relIndex, subgroupOf, comap_map_eq_self_of_injective K.subtype_injective,
    index_ker]
  apply card_le_index_of_characters (fun i : f.range => i.val) Subtype.val_injective
    (A.subgroupOf B)
  rintro ⟨_, x, rfl⟩ a ha
  exact w.commutator (kg x.property) ha

end Pairing

/-- Full ramification makes the pairing on B/A nondegenerate. -/
theorem inf_orthogonal (w : InvariantWeight G A χ) (ab : A ≤ B) (bk : B ≤ K)
    (kg : K ≤ G) (cent : ⁅K,B⁆ ≤ A) (full : NoRegularCosets B A χ) :
    B ⊓ w.orthogonal kg (bk.trans kg) cent = A := by
  have bg := bk.trans kg
  apply le_antisymm
  · rintro x ⟨hx, hc⟩
    have h := (w.mem_orthogonal kg bg cent).mp hc
    apply full x hx
    intro b hb _
    have mem := cent (commutator_mem_commutator h.1 hb)
    rw [← commutatorElement_inv x b, w.inv mem, h.2 b hb, inv_one]
  · intro x hx
    refine ⟨ab hx, (w.mem_orthogonal kg bg cent).mpr ⟨bk (ab hx), fun b hb => ?_⟩⟩
    have mem := cent (commutator_mem_commutator (bk hb) (ab hx))
    rw [← commutatorElement_inv b x, w.inv mem, w.commutator (bg hb) hx, inv_one]

/-- Split off the fully ramified central section. The complement modulo A
is normal in G and commutes with B under the invariant weight. -/
theorem exists_orthogonal (w : InvariantWeight G A χ) [Finite E] (ab : A ≤ B) (bk : B ≤ K)
    (kg : K ≤ G) (nb : G ≤ normalizer (B : Set E)) (nk : G ≤ normalizer (K : Set E))
    (cent : ⁅K,B⁆ ≤ A) (full : NoRegularCosets B A χ) :
    ∃ C : Subgroup E, C ≤ K ∧ G ≤ normalizer (C : Set E) ∧ B ⊓ C = A ∧
      B ⊔ C = K ∧ ∀ c ∈ C, ∀ b ∈ B, χ ⁅c,b⁆ = 1 := by
  have bg := bk.trans kg
  let C := w.orthogonal kg bg cent
  have ck : C ≤ K := map_subtype_le _
  have nc := w.normalizes_orthogonal kg bg cent nb nk
  have meet : B ⊓ C = A := w.inf_orthogonal ab bk kg cent full
  refine ⟨C, ck, nc, meet, ?_, fun c hc => ((w.mem_orthogonal kg bg cent).mp hc).2⟩
  -- Compare [K : C] with [BC : C] = [B : A].
  have bound : C.relIndex K ≤ C.relIndex (B ⊔ C) := by
    rw [sup_comm, CoprimeInertia.relIndex_sup_of_normalizes (bg.trans nc)
      ((inf_comm C B).trans meet)]
    exact w.orthogonal_index_le kg bg cent
  have sub := sup_le bk ck
  have pos (H L : Subgroup E) : 0 < H.relIndex L := Nat.pos_of_ne_zero index_ne_zero_of_finite
  refine le_antisymm sub (relIndex_eq_one.mp (le_antisymm ?_ (pos _ _)))
  apply Nat.le_of_mul_le_mul_left _ (pos C (B ⊔ C))
  rwa [mul_one, relIndex_mul_relIndex C _ K le_sup_right sub]

end CatLib.ProjectiveRep.InvariantWeight
