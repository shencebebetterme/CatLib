/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:14:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleBimoduleEquivalence
public import CatLib.FusionCategory.Grading.PicardVanishing

/-! # The third obstruction and associative bimodule products

A family of universal products on the `M_g` induces an action on the center.
The obstruction in `H³(G, Inv(Z(C)))` vanishes exactly when one can choose
the binary products with balanced reassociations. The triple comparison
and its linearity are obtained from the universal properties of the
relative tensor products. There is no extra assumption about the triple
functors or their codomains.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]

/-- Vanishing only depends on the bimodule equivalence classes. -/
theorem InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_congr
    [CharZero k] {H : Type (u+1)} [Group H]
    {c d : H → InvertibleBimoduleClass.{u+1,u} k C C}
    (t : InvertibleBimoduleClass.IsMultiplicative c)
    (s : InvertibleBimoduleClass.IsMultiplicative d) (e : c = d) :
    t.obstruction₃ = 0 ↔ s.obstruction₃ = 0 := by
  subst d
  exact Iff.rfl

namespace PicardMultiplication
variable {G : Type u} [Group G] (P : PicardMultiplication k G C)

/-- Both bracketings of each triple of pieces are identified by a
bimodule equivalence of the common target, respecting all four squares. -/
theorem hasTripleComparisons : P.HasTripleComparisons := by
  intro g h l
  let (p : (P.piece l).carrier) : Projective p := projective_of_semisimple (P.piece l).semisimple p
  exact (P.product g h).exists_triple_equivalence (P.productTo (mul_assoc g h l))
    (P.product h l) (P.product g (h*l)) (P.piece g).rightBy (P.piece (g*h)).rightBy
    (P.piece (h*l)).leftBy (P.piece (g*(h*l))).leftBy (P.piece (g*(h*l))).rightBy
    (P.piece (g*(h*l))).semisimple (split_of_isAlgClosed _ k)

variable [CharZero k]

/-- For any fixed products realizing `t`, coherence of `t` is equivalent
to the existence of balanced reassociations on those products. -/
theorem RealizesComparisons.associative_iff_compatible {P : PicardMultiplication k G C}
    {t : P.centerRepresentatives.Comparisons} (w : P.RealizesComparisons t) :
    t.Associative ↔ ∃ a : P.Reassociation, P.CompatibleReassociation a :=
  w.associative_iff_reassociation P.hasTripleComparisons

/-- Vanishing of `O₃` allows a choice of associative products on the
original bimodule categories. Their two outer actions are unchanged. -/
theorem obstruction₃_eq_zero_iff_reassociation :
    P.obstruction₃ = 0 ↔ ∃ (t : P.centerRepresentatives.Comparisons)
      (a : (P.realizing t).Reassociation), (P.realizing t).CompatibleReassociation a :=
  P.obstruction₃_eq_zero_iff_reassociation_of_comparisons fun t => (P.realizing t).hasTripleComparisons

/-- Replacing each piece by an equivalent bimodule preserves vanishing. -/
theorem obstruction₃_eq_zero_congr (Q : PicardMultiplication k G C) (e : P.classOf = Q.classOf) :
    P.obstruction₃ = 0 ↔ Q.obstruction₃ = 0 :=
  P.liftedClass_multiplicative.obstruction₃_eq_zero_congr Q.liftedClass_multiplicative
    (funext fun i => congrFun e i.down)

/-- The vanishing criterion without chosen central isomorphisms. The new
products may use any representative of each prescribed class `[M_g]`. -/
theorem obstruction₃_eq_zero_iff_products :
    P.obstruction₃ = 0 ↔ ∃ Q : PicardMultiplication k G C,
      Q.classOf = P.classOf ∧ ∃ a : Q.Reassociation, Q.CompatibleReassociation a := by
  constructor
  · intro h
    obtain ⟨t,a,ha⟩ := P.obstruction₃_eq_zero_iff_reassociation.mp h
    exact ⟨P.realizing t,rfl,a,ha⟩
  · rintro ⟨Q,e,a,h⟩
    exact (Q.obstruction₃_eq_zero_congr P e).mp h.obstruction₃_eq_zero

end PicardMultiplication
end CatLib
