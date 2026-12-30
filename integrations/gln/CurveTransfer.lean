/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:51:17 +08:00
-/
import AnabelianGeometry.Foundations.Statements.PurityGLn.GaloisSide
import CatLib.FusionCategory.Frobenius.CurvePlaces

/-! # From the function-field Langlands theorem in gln to CatLib

The Galois side of LC is phrased for two embeddings of the algebraic
numbers. We show that its conclusion also works for an arbitrary
embedding between the coefficient fields, with the requested geometric
Frobenius convention.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

variable (ka K) in
/-- Inertia and geometric Frobenius at every extension of a place. -/
def places : Places (GK K) where
  Place := P ka K
  inertia v := {g | ∃ w, below w = v.1 ∧ InertAt g w}
  frobenius v := {x | ∃ w, below w = v.1 ∧ ∃ g, FrobAt g w ∧ g⁻¹ = x}

private theorem root_lift (j : HR.Qb →+* PadicAlgCl p)
    {a x : PadicAlgCl p} (ha : a ≠ 0) (ia : IsIntegral ℤ a) (h : IsIntegral ℤ (a*x)) :
    ∃ y, j y = x := by
  let := j.toAlgebra
  have alg : IsAlgebraic HR.Qb x := by
    have u := (ia.tower_top (A := HR.Qb)).isAlgebraic.inv.mul
      (h.tower_top (A := HR.Qb)).isAlgebraic
    rwa [inv_mul_cancel_left₀ ha] at u
  exact minpoly.mem_range_of_degree_eq_one HR.Qb x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible alg.isIntegral))

private theorem multiset_lift (j : HR.Qb →+* PadicAlgCl p)
    {a : PadicAlgCl p} (ha : a ≠ 0) (ia : IsIntegral ℤ a)
    (s : Multiset (PadicAlgCl p)) (hs : ∀ x ∈ s, IsIntegral ℤ (a*x)) :
    ∃ t : Multiset HR.Qb, t.map j = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := root_lift j ha ia (hs x (Multiset.mem_cons_self _ _))
    obtain ⟨ys,hys⟩ := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    exact ⟨y ::ₘ ys, by rw [Multiset.map_cons,hy,hys]⟩

/-- Changing coefficients preserves the unramified places and acts
on each multiset of Frobenius roots by the given embedding. -/
theorem companion_of_LC (lc : LC) [Finite ka] (hK : B.IsFunField ka K)
    (hp : (p : ka) ≠ 0) (hl : (ℓ : ka) ≠ 0) {d : ℕ} (σ : Gal K p d)
    (o : σ.IsIrreducibleFiniteOrderDet ka) (e : PadicAlgCl p →+* PadicAlgCl ℓ) :
    ∃ τ : Gal K ℓ d, τ.IsIrreducibleFiniteOrderDet ka ∧
      (∀ v : P ka K, τ.Unr v ↔ σ.Unr v) ∧
      ∀ v : P ka K, σ.Unr v → ∃ a, σ.HasFrobeniusRootsAt v a ∧
        τ.HasFrobeniusRootsAt v (a.map e) ∧ ∀ z ∈ a, ∀ io : PadicAlgCl p →+* ℂ, ‖io z‖ = 1 := by
  obtain ⟨sq,hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : PadicAlgCl p)
    (show 0 < 2 by decide)
  have nz : sq ≠ 0 := fun h => (Nat.cast_ne_zero.mpr (Nat.card_pos (α := ka)).ne')
    (hsq.symm.trans (by rw [h,zero_pow (by decide : 2 ≠ 0)]))
  have int : IsIntegral ℤ sq := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hsq]; exact isIntegral_natCast _)
  obtain ⟨atPlace,⟨E,_,data⟩,changePlace⟩ :=
    (lc ka K p sq d hK hp hsq).2.2.2.2 σ o
  let j := (IsAlgClosed.lift (R := ℚ) (S := HR.Qb) (M := PadicAlgCl p)).toRingHom
  obtain ⟨τ,t,matchAt⟩ := changePlace ℓ j (e.comp j) hl
  refine ⟨τ,t,fun v => (matchAt v).1,fun v hv => ?_⟩
  obtain ⟨a,ha,_⟩ := atPlace v hv
  have b := (data v a ha).2
  refine ⟨a,ha,?_,fun z hz => (b z hz).1⟩
  obtain ⟨s,es⟩ := multiset_lift j (pow_ne_zero ((d - 1) * v.deg) nz)
    (int.pow _) a (fun z hz => (b z hz).2.1)
  have ht := (matchAt v).2 s (by rwa [es])
  rw [← es,Multiset.map_map]
  exact ht

/-- Ramification is checked on the source, outside a finite set.
The target has the same Frobenius roots after mapping coefficients. -/
theorem root_transfer_of_LC (lc : LC) [Finite ka] (hK : B.IsFunField ka K)
    (hp : (p : ka) ≠ 0) (hl : (ℓ : ka) ≠ 0) : (places ka K).RootTransfer p ℓ := by
  intro d hd e M c f ram span det
  let σ : Gal K p d := ⟨M,c,f⟩
  have unr : ∀ v : P ka K, (places ka K).Unramified M v ↔ σ.Unr v := by
    intro v
    exact ⟨fun h w hw g hg => h g ⟨w,hw,hg⟩,fun h g ⟨w,hw,hg⟩ => h w hw g hg⟩
  have o : σ.IsIrreducibleFiniteOrderDet ka := by
    refine ⟨hd,?_,span,det⟩
    apply (ram.image (fun v : P ka K => v.1)).subset
    rintro _ ⟨v,rfl,h⟩
    exact ⟨v,fun u => h ((unr v).mp u),rfl⟩
  obtain ⟨τ,_,_,root⟩ := companion_of_LC lc hK hp hl σ o e
  refine ⟨τ.ρ,τ.cont,?_⟩
  rintro v hv _ ⟨w,hw,g,hg,rfl⟩
  obtain ⟨a,ha,ht,b⟩ := root v ((unr v).mp hv)
  have eq : (M g⁻¹).val.charpoly.roots = a := ha.2 w hw g hg
  rw [eq]
  exact ⟨ht.2 w hw g hg,fun io z hz => b z hz io⟩

end CatLib.Frobenius.Gln
