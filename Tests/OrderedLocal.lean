/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:53:56 +08:00
-/
import CatLib.TwoCategory.Local.Ordered.Interfaces
import CatLib.TwoCategory.Local.Ordered.Terminal

/-! # Ordered local module and interface client checks -/

noncomputable section
open CategoryTheory Bicategory
open CatLib CatLib.TwoCategory CatLib.TwoCategory.Gray CatLib.TwoCategory.Gray.Ordered
open CatLib.TwoCategory.Gray.Ordered.Alg
open scoped Pointwise

variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T : Alg P} (b : Braiding (gray P)) (f : S.alg.Hom T.alg)

example : S.alg.Braided b := S.braided b
example : S.square ≅ S.diagonalInterface := S.multiplicationIso

example (x : S.RightObject) : x.act.Holonomy (S.braided b) :=
  x.holonomy _

example (x y : S.Local b) :
    (LocallyDiscrete.mk x ⟶ LocallyDiscrete.mk y) ≌ x.hol.Map y.hol :=
  Local.localHomEquivalence _ _

example (x y : S.Local b) (z : LocallyDiscrete P) :
    (LocallyDiscrete.mk (x * y).obj ⟶ z) ≌
      Discrete (Relative.Balanced x.module y.positive.toLeft z) :=
  Local.tensorUniversal x y z

example : Symmetry (Local.braiding S b) := Local.symmetry _ _
example : Thin.StrictBraided (Local.induction S b) b (Local.braiding S b) :=
  Local.induction_braided _ _
example : (Local.drinfeld S b).functor.Braided := inferInstance

example : Alg (S.Local b) ≃ Extension S := algebraEquiv S b

example : StrictBraidedEquivalence
    (Local.braiding (internal b f) (Local.braiding S b)) (Local.braiding T b) :=
  successiveBraided b f

example (x : P) :
    successive b f (Local.free (internal b f) (Local.braiding S b) (Local.free S b x)) =
      Local.free T b x := successive_free _ _ _

example (e : Bicategory.Equivalence (modOf S) (modOf T)) :
    StrictBraidedEquivalence (Local.braiding S b) (Local.braiding T b) :=
  Local.ofModuleEquivalence _ e

section Center
variable (x : S ⟶ T) (y : T ⟶ S) (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T)

example : Biequivalence (Alg S.cornerCenter) (Alg T.cornerCenter) :=
  CondensedCenter.interfaces x y hx hy

example (A : Alg S.cornerCenter) :
    StrictBraidedEquivalence (Local.braiding A S.centerBraiding)
      (Local.braiding (CondensedCenter.carry x y hx hy A) T.centerBraiding) :=
  CondensedCenter.braided x y hx hy A

end Center

section Subgroups
variable {G : Type*} [Group G] (H K : Subgroup G)

example : (subgroup H ⟶ subgroup K) ≃o Set (DoubleCoset.Quotient (K : Set G) H) :=
  doubleCosets H K

example : Nonempty (Bicategory.Equivalence (subgroup H) (subgroup K)) ↔
    ∃ g : G, (K : Set G) * {g} = {g} * (H : Set G) :=
  subgroup_morita_iff H K

example : Nonempty (Bicategory.Equivalence (subgroup H) (subgroup K)) ↔
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K :=
  morita_iff_conjugate H K

end Subgroups

section Commutative
variable {G : Type*} [CommGroup G] (H : Subgroup G)

example : StrictBraidedEquivalence (Local.braiding (subgroup H) (powersetBraiding G))
    (powersetBraiding (G ⧸ H)) := quotientBraided H

example (m : SubgroupLocal H) :
    (∃ n : SubgroupLocal H, Nonempty ((gray (SubgroupLocal H)).DualPair ⟨m⟩ ⟨n⟩)) ↔
      ∃ g : G, m.obj = {g} * (H : Set G) := dual_iff_coset H m

example : ∃ m : SubgroupLocal H, m < 1 := proper_arrow H
example : ¬ (gray (SubgroupLocal H)).HasDuals := not_all_duals H

example [Nontrivial G] : 1 < (whole G).obj := whole_proper G
example : StrictBraidedEquivalence (Local.braiding (whole G) (braidingOfComm mul_comm))
    Local.terminalBraiding := whole_terminal G

example (A : Alg (supports G)) :
    Biequivalence (LocallyDiscrete (Interface (whole G) A)) (LocallyDiscrete Unit) :=
  Local.boundaryInterfaces (whole G) _ A ⟨whole_terminal G⟩

end Commutative

#print axioms rightAdjunction
#print axioms rightBiequivalence
#print axioms interfacesWatts
#print axioms RightObject.homEquivalence
#print axioms Relative.universal
#print axioms Relative.mappedIsColimit
#print axioms multiplicationEquivalence
#print axioms separable
#print axioms braided
#print axioms Local.forgetBiequivalence
#print axioms Local.holonomyEquiv
#print axioms Local.localHomEquivalence
#print axioms Local.tensorUniversal
#print axioms Local.underlying_cross
#print axioms Local.induction_braided
#print axioms Local.hasDuals
#print axioms algebraEquiv
#print axioms successiveBraided
#print axioms successive_induction
#print axioms Local.centerBraided
#print axioms Local.drinfeld_braided
#print axioms Local.ofModuleEquivalence
#print axioms Local.morita_iff_eq
#print axioms CondensedCenter.interfaces
#print axioms CondensedCenter.braided
#print axioms CondensedCenter.induction
#print axioms quotientBraided
#print axioms dual_iff_coset
#print axioms successiveSubgroups
#print axioms interfaceCosets
#print axioms subgroup_morita_iff
#print axioms morita_iff_conjugate
#print axioms conjugateCondensation
#print axioms Local.terminal_iff
#print axioms Local.boundary_unique
#print axioms Local.boundaryInterfaces
#print axioms whole_terminal
#print axioms whole_iff
#print axioms collapse_of_local_zero
#print axioms not_simple_identity
