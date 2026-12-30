/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:19:11 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Atoms
public import CatLib.FusionCategory.SuperWitt.Simple.OrdinaryPieces

/-! # The whole subcategory lattice in terms of s-simple factors

Write `E` for the symmetric center of a slightly degenerate braided fusion
category with no nontrivial Tannakian subcategories. Every subcategory
`S` is determined by its pointed part and the set of s-simple factors
of its saturation `S ⊔ E`. If the pointed part omits `E`, each selected
factor must split as a nondegenerate category times super vector spaces.

The proof uses the index bound for atoms. It gives uniqueness of the
ordinary nonpointed factor inside each split s-simple category, even
when the odd line is not among the chosen generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T U : ClosedSimpleClasses ℂ X.C}

/-- Every subcategory whose saturation contains `T` already contains
its ordinary nonpointed factor, when one exists. -/
theorem restrict_factor_le_iff (n : ¬ E ≤ S) (t : T ∈ factors X (S ⊔ E)) :
    S ⊓ T ≤ U ↔ T ≤ U ⊔ E := by
  rw [← nonpointed_atom_le_sup_iff (A := U) (restrict_factor_isAtom X n t)
    (restrict_factor_nonpointed X t) X.fpDim_center.le]
  exact ⟨fun l => (restrict_factor X t).ge.trans (sup_le l le_sup_right),
    fun l => inf_le_right.trans l⟩

/-- An s-simple factor admits at most one complement to the odd line. -/
theorem SSimple.complement_unique (t : SSimple T)
    (s : ¬ E ≤ S) (e : S ⊔ E = T) (u : ¬ E ≤ U) (d : U ⊔ E = T) : S = U := by
  have j : S ≤ T := le_sup_left.trans_eq e
  have k : U ≤ T := le_sup_left.trans_eq d
  have r := (restrict_factor_le_iff X (U := U) s ((mem_factors X).mpr ⟨t,e.ge⟩)).mpr d.ge
  have q := (restrict_factor_le_iff X (U := S) u ((mem_factors X).mpr ⟨t,d.ge⟩)).mpr e.ge
  exact le_antisymm ((inf_eq_left.mpr j).ge.trans r) ((inf_eq_left.mpr k).ge.trans q)

/-- Pointed data and s-simple factors, subject to the condition for
omitting the odd line. The order is componentwise inclusion. -/
abbrev FactorCoordinates :=
  {p : Set.Iic (P) × Set.Iic (factors X ⊤) //
    E ≤ p.1.val ∨ ∀ T ∈ p.2.val, ∃ U : Sub, ¬ E ≤ U ∧ U ⊔ E = T}

def factorCoordinates (S : Sub) : FactorCoordinates X :=
  ⟨(⟨S ⊓ P,show S ⊓ P ≤ P from inf_le_right⟩,⟨factors X (S ⊔ E),factors_mono X le_top⟩),by
    by_cases s : E ≤ S
    · exact Or.inl (le_inf s (center_le_pointed X))
    exact Or.inr fun T t => ⟨S ⊓ T,fun h => s (h.trans inf_le_left),restrict_factor X t⟩⟩

variable (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C)
include nt

/-- The condition on coordinates omitting the odd line amounts to a
unique nondegenerate complement in each selected factor. -/
theorem SSimple.ordinaryComplement_iff (t : SSimple T) :
    (∃ U : Sub, ¬ E ≤ U ∧ U ⊔ E = T) ↔
    ∃! U : Sub, IsMugerNondegenerate U.Category ∧ U ⊔ E = T := by
  constructor
  · rintro ⟨U,n,e⟩
    refine ⟨U,⟨(nondegenerate_iff_not_contains_center X nt U).mpr n,e⟩,?_⟩
    exact fun V h => t.complement_unique X
      ((nondegenerate_iff_not_contains_center X nt V).mp h.1) h.2 n e
  · rintro ⟨U,⟨v,e⟩,_⟩
    exact ⟨U,(nondegenerate_iff_not_contains_center X nt U).mp v,e⟩

/-- The subcategory itself has a unique decomposition into a pointed
subcategory above its intrinsic center and a subset of its factors. -/
theorem decomposition_unique (S : Sub) :
    ∃! p : Set.Icc (S ⊓ E) (S ⊓ P) × Set.Iic (factors X (S ⊔ E)),
      p.1.val ⊔ p.2.val.sup (fun T => S ⊓ T) = S := by
  let i : Set.Icc (S ⊓ E) S := ⟨S,inf_le_left,le_rfl⟩
  let e := factorInterval X nt S
  refine ⟨e i, decompose_subcategory X nt S,fun p h => ?_⟩
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact Subtype.ext ((factorInterval_symm X nt S p).trans h)

/-- In particular any choice of ambient s-simple factors that generates
`X` with a pointed part over the center is the canonical one. -/
theorem generates_iff (a : E ≤ S) (p : S ≤ P) {F : Finset (Sub)}
    (f : ∀ T ∈ F, SSimple T) :
    S ⊔ F.sup id = ⊤ ↔ S = P ∧ F = factors X ⊤ := by
  constructor
  · intro e
    have g : F ≤ factors X ⊤ := fun T t => (mem_factors X).mpr ⟨f T t,le_top⟩
    obtain ⟨u,v⟩ := recover_factors X nt a p g
    rw [e,top_inf_eq] at u
    rw [e] at v
    exact ⟨u.symm,v.symm⟩
  · rintro ⟨rfl,rfl⟩
    simpa only [top_inf_eq] using (decomposition_inside X nt le_top).1

theorem le_iff_factorCoordinates :
    S ≤ U ↔ S ⊓ P ≤ U ⊓ P ∧ factors X (S ⊔ E) ≤ factors X (U ⊔ E) := by
  refine ⟨fun l => ⟨inf_le_inf_right _ l,factors_mono X (sup_le_sup_right l _)⟩,?_⟩
  rintro ⟨p,f⟩
  conv_lhs => rw [← decompose_subcategory X nt S]
  refine sup_le (p.trans inf_le_left) (Finset.sup_le ?_)
  intro T t
  have e := ((mem_factors X).mp (f t)).2
  by_cases s : E ≤ S
  · have u := ((le_inf s (center_le_pointed X)).trans p).trans inf_le_left
    exact inf_le_right.trans (e.trans_eq (sup_eq_left.mpr u))
  exact (restrict_factor_le_iff X s t).mpr e

private theorem join_lifts (a : S ≤ P) (n : ¬ E ≤ S) {F : Finset (Sub)}
    (f : F ≤ factors X ⊤) (lifts : ∀ T ∈ F, ∃ U : Sub, ¬ E ≤ U ∧ U ⊔ E = T) :
    ∃ R : Sub, S ≤ R ∧ ¬ E ≤ R ∧ R ⊔ E = S ⊔ E ⊔ F.sup id := by
  induction F using Finset.induction_on with
  | empty => exact ⟨S,le_rfl,n,by simp⟩
  | @insert T F h ih =>
    have g : F ≤ factors X ⊤ := fun _ u => f (Finset.mem_insert_of_mem u)
    obtain ⟨R,r,b,e⟩ := ih g (fun W w => lifts W (Finset.mem_insert_of_mem w))
    obtain ⟨D,d,m⟩ := lifts T (Finset.mem_insert_self ..)
    have t := ((mem_factors X).mp (f (Finset.mem_insert_self T F))).1
    have q : D ≤ T := le_sup_left.trans_eq m
    have atom : IsAtom D := by
      simpa only [inf_eq_left.mpr q] using
        restrict_factor_isAtom X d ((mem_factors X).mpr ⟨t,m.ge⟩)
    have v : ¬ D ≤ R ⊔ E := by
      intro u
      have j := (mem_factors X).mpr ⟨t,m.ge.trans (sup_le u le_sup_right)⟩
      rw [e,(recover_factors X nt le_sup_right
        (sup_le a (center_le_pointed X)) g).2] at j
      exact h j
    have cap : (R ⊔ E) ⊓ D = ⊥ := atom.2 _
      (lt_of_le_of_ne inf_le_right fun k => v (k.ge.trans inf_le_left))
    have meet : (R ⊔ E) ⊓ (R ⊔ D) = R := by
      rw [inf_sup_of_le _ _ _ le_sup_left,cap,sup_bot_eq]
    refine ⟨R ⊔ D,r.trans le_sup_left,fun u => b ((le_inf le_sup_right u).trans_eq meet),?_⟩
    calc
      _ = R ⊔ E ⊔ (D ⊔ E) := by simp [sup_assoc,sup_left_comm]
      _ = _ := by rw [e,m,Finset.sup_insert,id_eq,sup_right_comm,sup_assoc]

theorem exists_factorCoordinates (p : FactorCoordinates X) :
    ∃ S : Sub, factorCoordinates X S = p := by
  obtain ⟨⟨⟨A,a⟩,⟨F,f⟩⟩,v⟩ := p
  change E ≤ A ∨ ∀ T ∈ F, ∃ U : Sub, ¬ E ≤ U ∧ U ⊔ E = T at v
  by_cases h : E ≤ A
  · obtain ⟨r,j⟩ := recover_factors X nt h a f
    refine ⟨A ⊔ F.sup id,Subtype.ext (Prod.ext (Subtype.ext r) (Subtype.ext ?_))⟩
    exact (congrArg (factors X) (sup_eq_left.mpr (h.trans le_sup_left))).trans j
  obtain ⟨R,r,n,e⟩ := join_lifts X nt a h f (v.resolve_left h)
  obtain ⟨z,y⟩ := recover_factors X nt le_sup_right (sup_le a (center_le_pointed X)) f
  refine ⟨R,Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · change R ⊓ P = A
    have d : R ⊓ P ≤ A ⊔ E :=
      (inf_le_inf_right _ (le_sup_left.trans_eq e)).trans_eq z
    exact le_antisymm ((le_inf inf_le_left d).trans_eq
      (intervalOrder_restrict ((inf_center_of_not_le X n).le.trans bot_le) r)) (le_inf r a)
  · exact (congrArg (factors X) e).trans y

/-- All fusion subcategories, including those missing the odd line,
ordered by inclusion. -/
def fullFactorOrder : Sub ≃o FactorCoordinates X where
  toEquiv := Equiv.ofBijective (factorCoordinates X)
    ⟨fun _ _ h => le_antisymm ((le_iff_factorCoordinates X nt).mpr
      (show factorCoordinates X _ ≤ factorCoordinates X _ from h.le))
      ((le_iff_factorCoordinates X nt).mpr
        (show factorCoordinates X _ ≤ factorCoordinates X _ from h.ge)),
      exists_factorCoordinates X nt⟩
  map_rel_iff' := fun {_ _} => (le_iff_factorCoordinates X nt).symm

@[simp] theorem fullFactorOrder_pointed (S : Sub) :
    (fullFactorOrder X nt S).val.1.val = S ⊓ P := rfl

@[simp] theorem fullFactorOrder_factors (S : Sub) :
    (fullFactorOrder X nt S).val.2.val = factors X (S ⊔ E) := rfl

theorem fullFactorOrder_centralizer (S : Sub) :
    (fullFactorOrder X nt S.centralizer).val.1.val = (S ⊓ P).centralizer ⊓ P ∧
      (fullFactorOrder X nt S.centralizer).val.2.val =
        factors X ⊤ \ (fullFactorOrder X nt S).val.2.val := by
  have p := pointed_centralizer X nt (show E ≤ S ⊔ E from le_sup_right)
  have f := factors_centralizer X nt (show E ≤ S ⊔ E from le_sup_right)
  rw [centralizer_sup_mugerCenter,pointed_sup_center,centralizer_sup_mugerCenter] at p
  rw [centralizer_sup_mugerCenter] at f
  rw [fullFactorOrder_pointed,fullFactorOrder_factors,fullFactorOrder_factors,
    sup_eq_left.mpr (centralizer_antitone le_top)]
  exact ⟨p,f⟩

end CatLib.SuperWitt
