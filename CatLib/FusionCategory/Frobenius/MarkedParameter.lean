/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:16:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LineRamification
public import CatLib.FusionCategory.Frobenius.LocalInertiaPowers

/-! # The horizontal valuation of a parameter on a marked line -/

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


theorem constant_part (b : MvPolynomial Unit k) : ∃ a, X () ∣ b - C a := by
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨a,by simp⟩
  | add x y a b =>
    obtain ⟨c,v⟩ := a
    obtain ⟨d,w⟩ := b
    exact ⟨c+d,by rw [map_add,add_sub_add_comm]; exact dvd_add v w⟩
  | mul_X x i _ => exact ⟨0,by simp⟩

def constants (k : Type) [Field k] [Algebra k N] (U : ValuationSubring N) : Prop :=
  ∀ a, algebraMap k N a ∈ U

theorem constants.val (h : constants k U) {a : k} (ne : a ≠ 0) :
    U.valuation (algebraMap k N a) = 1 := by
  have u := (U.valuation_le_one_iff _).mpr (h a⁻¹)
  rw [map_inv₀,map_inv₀,inv_le_one₀ (U.valuation.pos_iff.mpr
    ((map_ne_zero_iff _ (algebraMap k N).injective).mpr ne))] at u
  exact le_antisymm ((U.valuation_le_one_iff _).mpr (h _)) u

def constants.map (h : constants k U) : k →+* ResidueField U :=
  (residue U).comp ((algebraMap k N).codRestrict U.toSubring h)

theorem constants.divisor (h : constants k U) (small : U.valuation t < 1) :
    Divisor (pt t) (X () : MvPolynomial Unit k) U := by
  have mem (a : MvPolynomial Unit k) : aeval (pt t) a ∈ U := by
    induction a using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact h a
    | add x y b c => rw [map_add]; exact U.toSubring.add_mem b c
    | mul_X a i b =>
      rw [map_mul,aeval_X]
      exact U.toSubring.mul_mem b ((U.valuation_le_one_iff _).mp small.le)
  have sm (a : MvPolynomial Unit k) (d : X () ∣ a) : U.valuation (aeval (pt t) a) < 1 := by
    obtain ⟨b,rfl⟩ := d
    rw [map_mul,aeval_X,map_mul]
    exact (mul_le_of_le_one_right zero_le ((U.valuation_le_one_iff _).mpr (mem b))).trans_lt small
  refine ⟨X_prime,mem,fun a => ⟨fun m => ?_,sm a⟩⟩
  obtain ⟨b,v⟩ := constant_part a
  by_cases e : b = 0
  · simpa [e] using v
  have w := sm _ v
  rw [map_sub,aeval_C,U.valuation.map_sub_swap] at w
  have l := (U.valuation.map_add _ _).trans_lt (max_lt w m)
  rw [sub_add_cancel,h.val e] at l
  exact (lt_irrefl _ l).elim

theorem constants.rational_residue (h : constants k U) (small : U.valuation t < 1)
    (hx : x ∈ fixedField k (pt t)) (m : x ∈ U) :
    residue U ⟨x,m⟩ ∈ h.map.range := by
  let d := h.divisor small
  let R := MvPolynomial Unit k
  let f : R →+* U := (aeval (pt t) : R →ₐ[k] N).toRingHom.codRestrict U.toSubring d.mem
  let g := (residue U).comp f
  have lift (p : R) : ∃ a, h.map a = g p := by
    obtain ⟨a,b⟩ := constant_part p
    have eq : g (p-C a) = 0 := (residue_eq_zero_iff _).mpr
      ((U.valuation_lt_one_iff _).mpr ((d.small _).mpr b))
    rw [map_sub,sub_eq_zero] at eq
    refine ⟨a,Eq.trans ?_ eq.symm⟩
    exact congrArg (residue U) (Subtype.ext (aeval_C (pt t) a).symm)
  obtain ⟨a,b,ne,r⟩ := d.fraction hx m
  have nz : g b ≠ 0 := fun z => ne ((d.small b).mp
    ((U.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp z)))
  obtain ⟨i,hi⟩ := lift a
  obtain ⟨j,hj⟩ := lift b
  refine ⟨i/j,?_⟩
  rw [map_div₀,hi,hj,div_eq_iff nz]
  exact congrArg (residue U) (show f a = ⟨x,m⟩ * f b from Subtype.ext r.symm)

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
