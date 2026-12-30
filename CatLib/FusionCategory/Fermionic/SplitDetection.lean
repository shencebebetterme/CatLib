/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:27:24 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Four
public import CatLib.FusionCategory.SuperWitt.PointedFactorization
public import CatLib.FusionCategory.SuperWitt.Simple.CompleteFactors

/-! # Detecting split slightly degenerate categories on their factors

A nondegenerate subcategory splits off the transparent odd line exactly
when they generate the whole category. For a complex slightly degenerate
category without nontrivial Tannakian subcategories the criterion can be
checked independently on each s-simple factor. This connects the split
criterion of Bruillard et al., Theorem 3.1, with the decomposition of
Davydov–Nikshych–Ostrik, Theorem 4.13.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory ClosedSimpleClasses SuperWitt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1600000

section Field

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

theorem split_of_pointed (B : Model k) (pt : IsPointedTensorCategory (C := B.C)) :
    Split B := by
  let := SimpleClass.fintype k B.C
  obtain ⟨S,nd,_,⟨e⟩⟩ := B.base.exists_pointed_factorization pt
  let := BraidedFusionCategory.ofExisting k S.Category
  exact ⟨Witt.ofCategory k S.Category nd,
    ⟨(DeligneTensorProduct.braidedSwap k S.Category (SVec k)).trans e⟩⟩

variable (X : Model k) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses k X.C
local notation "E" => centralizer (⊤ : Sub)

/-- A splitting of a subcategory can be witnessed by actual subcategories
of the original category. -/
theorem split_iff_join_center {S : Sub} (a : E ≤ S) {B : Model k}
    (e : LinearBraidedEquivalence k B.C S.Category) :
    Split B ↔ ∃ U : Sub, IsMugerNondegenerate U.Category ∧ U ⊔ E = S := by
  constructor
  · intro h
    obtain ⟨D,⟨j⟩,d⟩ := split_iff_half.mp h
    let := SimpleClass.fintype k D.C
    let b : LinearBraidedEmbedding k B.C S.Category :=
      { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
    let f := (j.trans b).trans S.braidedEmbedding
    let U := FusionImage.classes k f.F f.ff
    have nd : IsMugerNondegenerate U.Category :=
      FusionImage.nondegenerate_image k f.F f.ff D.nd
    have u : U ≤ S := by
      apply (property_le_iff ..).mp
      intro W w
      obtain ⟨V,⟨i⟩⟩ := (FusionImage.property k f.F f.ff W).mp w
      exact S.property.prop_of_iso i ((j.trans b).F.obj V).property
    have cap : U ⊓ E = ClosedSimpleClasses.trivial k :=
      le_antisymm ((inf_le_inf_left U (centralizer_antitone le_top)).trans_eq
        (U.nondegenerate_iff_inf_centralizer.mp nd)) (trivial_le _)
    have m := U.fpDim_mul_eq_sup_mul_inf (E)
    rw [cap,fpDim_trivial,mul_one,X.fpDim_center] at m
    have v : U.fpDim = fusionGlobalFPDim (C := D.C) k := FusionImage.fpDim k f.F f.ff
    rw [v,d] at m
    refine ⟨U,nd,(sup_le u a).eq_of_not_lt fun lt => (strictMono_fpDim lt).ne ?_⟩
    exact m.symm.trans (fusionGlobalFPDim_equivalence k e.equiv)
  · rintro ⟨U,nd,rfl⟩
    exact ⟨Witt.ofCategory k U.Category nd,⟨(X.saturationEquivalence nd).trans e.symm⟩⟩

theorem split_iff_complement :
    Split X ↔ ∃ U : Sub, IsMugerNondegenerate U.Category ∧ U ⊔ E = ⊤ :=
  split_iff_join_center X le_top (topBraidedEquivalence k X.C).symm

end Field

variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C)

theorem split_piece_iff {S : Sub} (h : E ≤ S) :
    Split (piece X S h nt) ↔ ∃ U : Sub, ¬ E ≤ U ∧ U ⊔ E = S := by
  rw [split_iff_join_center X h LinearBraidedEquivalence.refl]
  simp only [nondegenerate_iff_not_contains_center X nt]

/-- The pointed part always splits. Independent splittings of the
s-simple factors suffice to split any subcategory over sVec. -/
theorem split_subcategory_iff {S : Sub} (a : E ≤ S) {B : Model ℂ}
    (e : LinearBraidedEquivalence ℂ B.C S.Category) :
    Split B ↔ ∀ T : Sub, ∀ t : SSimple T, T ≤ S → Split (piece X T t.center nt) := by
  rw [split_iff_join_center X a e]
  constructor
  · rintro ⟨U,nd,b⟩ T t l
    have n := (nondegenerate_iff_not_contains_center X nt U).mp nd
    exact (split_piece_iff X nt t.center).mpr
      ⟨U ⊓ T,fun u => n (u.trans inf_le_left),intervalOrder_extend t.center (l.trans_eq b.symm)⟩
  intro h
  obtain ⟨A,n,d⟩ := (split_piece_iff X nt (center_le_pointed X)).mp
    (split_of_pointed _ (invertibles_pointed ℂ X.C))
  have p : A ≤ P := le_sup_left.trans_eq d
  have ok : ∀ T ∈ factors X S, ∃ U : Sub, ¬ E ≤ U ∧ U ⊔ E = T := by
    intro T t
    obtain ⟨u,l⟩ := (mem_factors X).mp t
    exact (split_piece_iff X nt u.center).mp (h T u l)
  let r : FactorCoordinates X := ⟨(⟨A ⊓ S,inf_le_left.trans p⟩,
    ⟨factors X S,factors_mono X le_top⟩),Or.inr ok⟩
  obtain ⟨D,g⟩ := exists_factorCoordinates X nt r
  have pa : D ⊓ P = A ⊓ S := congrArg (fun c : FactorCoordinates X => c.val.1.val) g
  have fa : factors X (D ⊔ E) = factors X S :=
    congrArg (fun c : FactorCoordinates X => c.val.2.val) g
  refine ⟨D,(nondegenerate_iff_not_contains_center X nt D).mpr (fun v =>
    n (((le_inf v (center_le_pointed X)).trans_eq pa).trans inf_le_left)),?_⟩
  have cap : A ⊓ S ⊔ E = S ⊓ P := by
    rw [← d,inf_comm S,sup_comm A,inf_comm (E ⊔ A),inf_sup_of_le _ _ _ a,sup_comm,inf_comm]
  have q := (decomposition_inside X nt (show E ≤ D ⊔ E from le_sup_right)).1
  rw [pointed_sup_center,pa,cap,fa] at q
  exact q.symm.trans (decomposition_inside X nt a).1

theorem split_iff_factors :
    Split X ↔ ∀ T : Sub, ∀ t : SSimple T, Split (piece X T t.center nt) := by
  simpa only [le_top,forall_true_left] using
    (split_subcategory_iff X nt le_top (topBraidedEquivalence ℂ X.C).symm)

/-- Among subcategories containing the transparent center there is
a greatest split one. It contains all the invertibles and precisely
those s-simple factors that split. -/
theorem greatest_split :
    ∃ Q : Sub, ∃ b : P ≤ Q, Split (piece X Q ((center_le_pointed X).trans b) nt) ∧
      ∀ S : Sub, ∀ a : E ≤ S, Split (piece X S a nt) ↔ S ≤ Q := by
  let F := (factors X ⊤).filter fun T => ∃ t : SSimple T, Split (piece X T t.center nt)
  have f : F ≤ factors X ⊤ := Finset.filter_subset _ _
  let Q : Sub := P ⊔ F.sup id
  have p : P ≤ Q := le_sup_left
  have q := (center_le_pointed X).trans p
  have g : factors X Q = F := (recover_factors X nt (center_le_pointed X) le_rfl f).2
  have test (S : Sub) (a : E ≤ S) : Split (piece X S a nt) ↔ S ≤ Q := by
    rw [split_subcategory_iff X nt a LinearBraidedEquivalence.refl,
      le_iff_factorCoordinates X nt, sup_eq_left.mpr a, sup_eq_left.mpr q, g]
    constructor
    · intro h
      refine ⟨le_inf (inf_le_right.trans p) inf_le_right,fun T t => ?_⟩
      obtain ⟨u,l⟩ := (mem_factors X).mp t
      exact Finset.mem_filter.mpr ⟨(mem_factors X).mpr ⟨u,le_top⟩,u,h T u l⟩
    · rintro ⟨_,k⟩ T t l
      obtain ⟨_,u,v⟩ := Finset.mem_filter.mp (k ((mem_factors X).mpr ⟨t,l⟩))
      exact v
  exact ⟨Q,p,(test Q q).mpr le_rfl,test⟩

/-- For any given minimal extension, finding a nondegenerate
four-dimensional subcategory around the fermion is equivalent to the
same intrinsic splitting tests. -/
theorem four_iff_factors {Y : Witt.Model ℂ} (i : LinearBraidedEmbedding ℂ X.C Y.C)
    (m : SuperWitt.IsMinimalExtension X Y i) :
    Four i ↔ ∀ T : Sub, ∀ t : SSimple T, Split (piece X T t.center nt) :=
  (half_iff_four i m).symm.trans (split_iff_half.symm.trans (split_iff_factors X nt))

end CatLib.Fermionic
