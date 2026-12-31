/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:12:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CenteredAction

/-! # Reducing the algebraic numbers at a prime and iterating a lift -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable {p q : ℕ} {σ τ : RingAut k}

theorem AtCusp.mul (h : AtCusp V p σ) (e : AtCusp V q τ) : AtCusp V (q*p) (σ*τ) := by
  refine ⟨fun v => (h.stable _).trans (e.stable _),fun z m => ?_⟩
  have a := (preserves_small h.stable _).mpr (e.power z m)
  rw [map_sub] at a
  have l := (V.valuation.map_add _ _).trans_lt
    (max_lt a (h.power _ (V.pow_mem m q)))
  rw [sub_add_sub_cancel,← pow_mul] at l
  exact l

theorem AtCusp.pow (h : AtCusp V p σ) (n : ℕ) : AtCusp V (p^n) (σ^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ⟨fun _ => Iff.rfl,fun z _ => by change V.valuation (z-z^1) < 1; simp⟩
  | succ n ih =>
    rw [pow_succ,pow_succ']
    exact h.mul ih

section
variable [CharZero k]

theorem reduce_rational (V : ValuationSubring k) (a : V) (r : ℚ)
    (e : algebraMap ℚ k r = a.val) :
    (r.den : ResidueField V) ≠ 0 ∧ residue V a = r.num / (r.den : ResidueField V) := by
  have h : a * (r.den : V) = r.num := by
    apply V.subtype_injective
    rw [map_mul,map_natCast,map_intCast,show V.subtype a = algebraMap ℚ k r from e.symm,
      show algebraMap ℚ k r = (r : k) from rfl,Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have t := congrArg (residue V) h
  rw [map_mul,map_natCast,map_intCast] at t
  have ne : (r.den : ResidueField V) ≠ 0 := by
    intro d
    obtain ⟨b,c,u⟩ := (Rat.isCoprime_num_den r).map (Int.castRingHom (ResidueField V))
    simp only [map_natCast,Int.coe_castRingHom,← t,d,mul_zero,zero_add] at u
    exact zero_ne_one u
  exact ⟨ne,(eq_div_iff ne).mpr t⟩

theorem prime_algebraic [Algebra.IsAlgebraic ℚ k] (V : ValuationSubring k)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) (ResidueField V)] :
    Algebra.IsAlgebraic (ZMod p) (ResidueField V) := by
  apply residue_algebraic (k := ℚ)
  rintro x ⟨r,e⟩
  exact ⟨r.num / (r.den : ZMod p),by
    rw [map_div₀,map_intCast,map_natCast,(reduce_rational V x r e).2]⟩

end

theorem residue_equiv [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]
    (V : ValuationSubring k) (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p]
    (l : Type) [Field l] [Algebra (ZMod p) l] [IsAlgClosure (ZMod p) l] :
    Nonempty (ResidueField V ≃+* l) := by
  let _ := ZMod.algebra (ResidueField V) p
  have : IsAlgClosure (ZMod p) (ResidueField V) :=
    ⟨ValuedDescent.closed_residue V,prime_algebraic V p⟩
  exact ⟨(IsAlgClosure.equiv (ZMod p) (ResidueField V) l).toRingEquiv⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
