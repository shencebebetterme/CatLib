/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:03:02 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticCriterion
public import CatLib.GroupTheory.SymplecticSL2
public import CatLib.GroupTheory.PSLPrimeField

/-! # The Howlett–Isaacs prime tests for projective symplectic groups

Embed SL₂ over a degree d extension by restriction of scalars and divide
by any central subgroup. The projective kernel lies in the center of
SL₂ by injectivity before passage to the quotient. For rank n ≥ 3 the
proof applies except over the binary field at ranks three and four.
-/

public section
namespace CatLib

open Module Subgroup Matrix
open scoped MatrixGroups

/-- The projective symplectic group, using Mathlib's indexing of the
standard alternating form by two copies of the same index type. -/
abbrev ProjectiveSymplecticGroup (ι F : Type*) [Fintype ι] [DecidableEq ι] [Field F] :=
  symplecticGroup ι F ⧸ center (symplecticGroup ι F)

namespace SymplecticPrime

universe w
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]

omit [Finite F] in
/-- Bound the order of every symplectic quotient by that of the
ambient general linear group. -/
theorem order_dvd (N : Subgroup (symplecticGroup ι F)) [N.Normal] :
    Nat.card (symplecticGroup ι F ⧸ N) ∣ Nat.card (GL (Fin (2*Nat.card ι)) F) := by
  let e : ι ⊕ ι ≃ Fin (2*Nat.card ι) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.card_eq_fintype_card, two_mul])
  let f := (reindexAlgEquiv F F e).toMonoidHom.comp (symplecticGroup ι F).subtype
  refine (card_quotient_dvd_card N).trans (card_dvd_of_injective f.toHomUnits ?_)
  exact fun _ _ h => Subtype.ext ((reindexAlgEquiv F F e).injective (congrArg Units.val h))

/-- Any central quotient contains a projective SL₂ section for every
extension of degree no larger than the rank. -/
theorem extension_section (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (cent : N ≤ center (symplecticGroup ι F)) {d : ℕ} (hd : 0 < d) (lo : d ≤ Nat.card ι) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E), Nat.card E = Nat.card F ^ d ∧
      ∃ f : SL(2,E) →* (symplecticGroup ι F ⧸ N), f.ker ≤ center SL(2,E) := by
  obtain ⟨E,_,_,_,_,dim,card⟩ := PSLPrime.exists_extension F hd
  let e : Fin d ⊕ Fin (Nat.card ι - d) ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.add_sub_of_le lo])
  let b := finBasisOfFinrankEq F E dim
  let g := embedSL2 e b
  refine ⟨E, inferInstance, inferInstance, card, (QuotientGroup.mk' N).comp g, ?_⟩
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  exact (comap_mono cent).trans (comap_center_le_center (embedSL2_injective e b))

/-- Both prime tests for the symplectic group modulo any central subgroup. -/
theorem central_quotient (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (cent : N ≤ center (symplecticGroup ι F))
    (hn : 3 ≤ Nat.card ι) (exc : 2 < Nat.card F ∨ 5 ≤ Nat.card ι) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (symplecticGroup ι F ⧸ N) ∧
      SatisfiesMp.{w} (symplecticGroup ι F ⧸ N) p ∧ SatisfiesCp (symplecticGroup ι F ⧸ N) p := by
  obtain ⟨d,p,hd,odd,lo,hi,hp,cop,nt,ord⟩ := choose_degree hn Finite.one_lt_card exc
  obtain ⟨E,_,_,card,f,ker⟩ := extension_section N cent (by omega : 0 < d) lo
  exact ⟨p,hp,criterion hd odd (by omega) (by omega) hp cop nt ord card (order_dvd N) f ker⟩

end SymplecticPrime

end CatLib
