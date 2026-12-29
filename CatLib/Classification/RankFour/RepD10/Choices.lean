/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:31:04 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.TensorClasses
public import CatLib.Models.RepD10.Crossings
public import CatLib.FusionCategory.FSymbol.TwistOfSymbols
public import CatLib.FusionCategory.FSymbol.BraidingExt

/-! # Exact choices on a fixed dihedral category

Before dividing by tensor autoequivalences the ordinary tensor class
has five braidings. The crossing eigenvalue in the second doublet
inside the square of the first is its first doublet twist. The
transposition therefore pairs off four of these choices.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD10.Marking
open CategoryTheory TensorCategory FSymbol Symbols FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

theorem crossings [BraidedCategory C] :
    Q.presentation.basis.rSymbol 2 2 3 ^ 5 = 1 ∧ Q.presentation.basis.rSymbol =
      exchange (Q.presentation.basis.rSymbol 2 2 3) := by
  let P := Q.presentation
  have h := P.basis.rSymbol_hexagon
  have k := P.basis.rSymbolInv_hexagon
  rw [P.assoc,show (P.parameter : ℂ) = 1 from Q.untwisted] at h k
  exact form h k P.basis.isInverseBraiding (fun _ _ _ n => P.basis.rSymbol_eq_zero n)
    P.unital.rSymbol_left P.unital.rSymbol_right

/-- Read the eigenvalue on the doublet channel of the first doublet square. -/
def braidingParameter (b : BraidedCategory C) : Root := ⟨_,Q.crossings.1⟩

theorem braidingParameter_injective : Function.Injective Q.braidingParameter := by
  intro b c h
  have form' (d : BraidedCategory C) :
      Q.presentation.basis.crossings d = exchange (Q.braidingParameter d) := Q.crossings.2
  apply Q.presentation.basis.crossings_injective Q.presentation.generates
  rw [form',form',h]

private theorem fifth_eq {x y : ℂ} (hx : x ^ 5 = 1) (hy : y ^ 5 = 1)
    (h : y⁻¹ = x * x * (y * y)) : x = y := by
  have ny : y ≠ 0 := root_ne_zero ⟨_,hy⟩
  have sq : x ^ 2 = y ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 ny)
    rw [← pow_add y 2 3,hy,show x ^ 2 * y ^ 3 = x * x * (y * y) * y by ring,← h,inv_mul_cancel₀ ny]
  calc
    x = (x ^ 2) ^ 3 := by rw [← pow_mul,show 2 * 3 = 5 + 1 by decide,pow_succ,hx,one_mul]
    _ = y := by rw [sq,← pow_mul,show 2 * 3 = 5 + 1 by decide,pow_succ,hy,one_mul]

theorem braidingParameter_twist [b : BraidedCategory C] (r : RibbonStructure C) :
    (Q.braidingParameter b : ℂ) = twistScalar ℂ r (Q.indices 2) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let P := Q.presentation
  let t := r.toBraidingTwist
  have eq (a) : P.basis.twist t a = twistScalar ℂ r (Q.indices a) :=
    (twistScalar_of_iso r _ (eqToIso (Q.objects a).symm) (P.basis.twist_app P.generates t a)).symm
  have h := P.basis.balanced_twist P.generates t 2 2 3 (by decide)
  rw [eq,eq,RankFour.RepD10.twist_inv Q.table r] at h
  exact fifth_eq (Q.braidingParameter b).property (RankFour.RepD10.twist_pow Q.table r) h

/-- Realize a specified marked twist on the original tensor category. -/
theorem braidingParameter_surjective (u : (Q.parameter : ℂ) = 1) :
    Function.Surjective Q.braidingParameter := by
  intro z
  obtain ⟨P,h⟩ := (RankFour.RepD10.realizable_iff _).mpr z.property
  have same : Q.parameter = Marking.parameter P.identification :=
    Subtype.ext (u.trans (Marking.untwisted P.identification).symm)
  obtain ⟨E,l,⟨m⟩,i⟩ := (Q.based_iff_parameter P.identification).mpr same
  obtain ⟨⟨b,r⟩,_,tw⟩ := exists_ribbonChoices P.ribbon E.functor
  refine ⟨b,Subtype.ext ?_⟩
  have eq : SimpleClass.mapEquivalence E.functor (Q.indices 2) = P.labels 2 :=
    SimpleClass.eq_of_nonempty_rep_iso ⟨SimpleClass.mapRepIso E.functor _ ≪≫ (i 2).some⟩
  rw [Q.braidingParameter_twist r,
    ← twistScalar_map_equivalence r P.ribbon E tw,eq,h]

def braidings (u : (Q.parameter : ℂ) = 1) : BraidedCategory C ≃ Root :=
  Equiv.ofBijective Q.braidingParameter
    ⟨Q.braidingParameter_injective,Q.braidingParameter_surjective u⟩

theorem card_braidings :
    Nat.card (BraidedCategory C) = if (Q.parameter : ℂ) = 1 then 5 else 0 := by
  split_ifs with u
  · exact (Nat.card_congr (Q.braidings u)).trans (Complex.natCard_pow_eq 5 one_ne_zero)
  · let := not_nonempty_iff.mp (Q.braidable_iff.not.mpr u)
    exact Nat.card_of_isEmpty

/-- Each actual braiding admits a unique ribbon refinement. -/
def forgetRibbon : RibbonChoices C ≃ BraidedCategory C := by
  let f : RibbonChoices C → BraidedCategory C := Sigma.fst
  have sub (b : BraidedCategory C) : Subsingleton (RibbonStructure C) := by
    let := RankFour.RepD10.unique_pivot Q.table
    exact RibbonStructure.subsingleton_of_unique_pivot C
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨b,r⟩ ⟨c,s⟩ (e : b = c)
    subst c
    exact congrArg (fun r => (⟨b,r⟩ : RibbonChoices C)) ((sub b).elim r s)
  · intro b
    exact ⟨⟨b,(RankFour.RepD10.exists_ribbon Q.table).some⟩,rfl⟩

theorem card_ribbonChoices :
    Nat.card (RibbonChoices C) = if (Q.parameter : ℂ) = 1 then 5 else 0 :=
  (Nat.card_congr Q.forgetRibbon).trans Q.card_braidings

end CatLib.RepD10.Marking
