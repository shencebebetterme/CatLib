/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:15:32 +08:00
-/
module

public import CatLib.GroupTheory.PerfectBicharacter
public import CatLib.FusionCategory.Pointed.TripleIntertwiners
public import CatLib.GroupTheory.AlternatingCochain

/-! # The restricted alternating bicharacter for braidings on a pointed dual -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.SubgroupMaps
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] [Fintype G] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)
    (T : DoubleTriple ω)

omit [Fintype G] in
/-- The arguments b and c need not commute with each other. -/
theorem commuting_row (a b c : P.H) (ab : a.val*b.val=b.val*a.val) (ac : a.val*c.val=c.val*a.val) :
    P.ψ a b / P.ψ b a * (P.ψ a c / P.ψ c a) =
      doubleTheta ω a b c * (P.ψ a (b*c) / P.ψ (b*c) a) := by
  have abc : a.val*(b.val*c.val)=b.val*c.val*a.val := by
    rw [← mul_assoc,ab,mul_assoc,ac,mul_assoc]
  rw [doubleTheta,rightConjugation_of_commute abc,rightConjugation_of_commute ab]
  have e := congrArg Additive.ofMul (P.law a b c)
  have f := congrArg Additive.ofMul (P.law b c a)
  have g := congrArg Additive.ofMul (P.law b a c)
  rw [show a*b=b*a from Subtype.ext ab] at e
  rw [show a*c=c*a from Subtype.ext ac] at g
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul] at e f g ⊢
  linear_combination (norm := abel) e + f - g

set_option quotPrecheck false
local notation "L" => ↥(T.K ⊓ P.H : Subgroup G)
local notation "M" => ↥(T.H ⊓ P.H : Subgroup G)

/-- The paper's left scalar is the inverse of the right scalar in the triple.
This is its quotient by Alt(ψ). -/
def pairing (a : L) (x : M) : kˣ :=
  let b : P.H := ⟨a.val,a.property.2⟩
  let y : P.H := ⟨x.val,x.property.2⟩
  P.ψ b y / P.ψ y b / T.B a.val x.val

omit [Fintype G] in
theorem pairing_swap (a : L) (x : M) :
    pairing P T.swap x a = (pairing P T a x)⁻¹ := by
  simp only [pairing,DoubleTriple.swap,div_eq_mul_inv,inv_inv,mul_inv]
  ac_rfl

omit [Fintype G] in
theorem pairing_row (a : L) (x y : M) :
    pairing P T a (x*y) = pairing P T a x * pairing P T a y := by
  unfold pairing
  dsimp only
  rw [div_mul_div_comm,commuting_row P _ _ _ (T.commute a.property.1 x.property.1)
    (T.commute a.property.1 y.property.1),T.rows.mul a.property.1 x.property.1 y.property.1,
    mul_div_mul_left_eq_div]
  rfl

omit [Fintype G] in
theorem pairing_col (x : M) (a b : L) :
    pairing P T (a*b) x = pairing P T a x * pairing P T b x := by
  apply inv_injective
  rw [mul_inv,← pairing_swap,← pairing_swap,← pairing_swap]
  exact pairing_row P T.swap x a b

omit [Fintype G] in
theorem separates_iff : Separates P T ↔ ∀ a : L, (∀ x : M, pairing P T a x = 1) → a = 1 := by
  constructor
  · intro s a ha
    refine Subtype.ext (congrArg (fun t : P.H => t.val) (s ⟨a.val,a.property.2⟩ a.property.1 ?_))
    intro x hx
    exact (div_eq_one.mp (ha ⟨x.val,hx,x.property⟩)).symm
  · intro s a ha e
    refine Subtype.ext (congrArg (fun t : L => t.val) (s ⟨a.val,ha,a.property⟩ ?_))
    intro x
    exact div_eq_one.mpr (e ⟨x.val,x.property.2⟩ x.property.1).symm

def Perfect : Prop := (∀ a : L, (∀ x : M, pairing P T a x = 1) → a = 1) ∧
  ∀ x : M, (∀ a : L, pairing P T a x = 1) → x = 1

def Admissible : Prop := T.K ⊔ P.H = ⊤ ∧ T.H ⊔ P.H = ⊤ ∧ Perfect P T

include n in
theorem admissible_iff [CharZero k] :
    Admissible P T ↔ Transverse P T ∧ Nat.card T.K = Nat.card T.H := by
  let := T.normalK
  let := T.normalH
  rw [transverse_iff n,separates_iff]
  constructor
  · rintro ⟨l,m,s,r⟩
    refine ⟨⟨m,s⟩,?_⟩
    obtain ⟨le,e⟩ := FinitePairing.order (pairing P T) (pairing_col P T) (pairing_row P T) s
    exact (FinitePairing.cover T.K T.H P.H m le).mpr ⟨l,e.mpr r⟩
  · rintro ⟨⟨m,s⟩,eq⟩
    obtain ⟨le,e⟩ := FinitePairing.order (pairing P T) (pairing_col P T) (pairing_row P T) s
    obtain ⟨l,d⟩ := (FinitePairing.cover T.K T.H P.H m le).mp eq
    exact ⟨l,m,s,e.mp d⟩

end CatLib.GroupIndicator.SubgroupMaps
