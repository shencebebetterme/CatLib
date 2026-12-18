/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:05:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedGenerator
public import CatLib.FusionCategory.Frobenius.SelfDualGenerator
public import CatLib.FusionCategory.Frobenius.JointObstruction

/-! # Reduction to generators of degree two

Apply the balanced cover twice. In the second cover we can choose a
self-dual lift of nonidentity degree, which remains nonidentity on
restriction to its generated subcategory. The full cost is a factor
sixteen, independent of the Deligne power. The sign character pairs
the twists, leaving an integral fourth-root case or at least six twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Tower LocalChain
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

/-- The generator problem at a specified simple in a spherical category. -/
def DegreeTwoCase {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (x : SimpleClass C) : Prop :=
    IsTensorGenerator x.rep →
    Nonempty (x.rep ≅ x.repᘁ) → Nat.card (fusionUniversalGradingGroup ℂ C) = 2 →
    6 ≤ Fintype.card (SimpleClass C) →
    (∀ n, 4 ≤ (Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card) →
    (∀ n, orbitCount C n + 4 ≤ Fintype.card (SimpleClass C)) →
    ∀ V l, x ∉ V → JointObstruction p hs V l →
    (∀ z ∈ spectrum p hs x, -z ∈ spectrum p hs x) → Even (spectrum p hs x).card →
    (((spectrum p hs x).card = 4 ∧ IsIntegralFusion (C := C) ℂ ∧
      ∀ z ∈ spectrum p hs x, z ^ 4 = 1) ∨ 6 ≤ (spectrum p hs x).card) →
    Subgroup.zpowers ((fusionUniversalGrading ℂ C).degree x) = ⊤ →
    ¬ Nonempty (BraidedCategory C) → ¬ NilpotentSide x.rep →
    IsIntegral ℤ (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x))

/-- The two remaining spectral cases, subject in both instances to
one common prime and support for all stages and central restrictions. -/
def DegreeTwoGeneratorTest : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (x : SimpleClass C), DegreeTwoCase p hs x

/-- Keep the squared norm fixed through both covers and restriction. -/
def DegreeTwoNormTest (z : ℂ) : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (x : SimpleClass C),
    squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x) = z → DegreeTwoCase p hs x

theorem DegreeTwoGeneratorTest.at_norm (h : DegreeTwoGeneratorTest) (z : ℂ) : DegreeTwoNormTest z :=
  fun C _ _ _ _ _ p hs x _ => h C p hs x

namespace DeligneExchange
open BalancedCover
open scoped CatLib.BalancedCover.Cover
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

theorem of_marked_subcategory [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical) (i : SimpleClass C)
    (self : Nonempty (i.rep ≅ i.repᘁ))
    (nz : (semisimpleUniversalGrading ℂ C).degree i ≠ 1)
    (test : ∀ (S : ClosedSimpleClasses ℂ C) [Fintype (SimpleClass S.Category)]
      [IsFusionCategory ℂ (Center S.Category)] [Fintype (SimpleClass (Center S.Category))]
      (q : PivotalStructure S.Category) (hq : q.IsSpherical) (y : SimpleClass S.Category),
      Nonempty (y.rep.obj ≅ i.rep) →
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ y) = squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) →
      DegreeTwoCase q hq y) :
    IsIntegral ℤ (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)) := by
  apply of_generated_representative _ i.rep
  intro _ x gen iso
  let A := (Local.generated i.rep).Category
  let := fusionCategory_center ℂ A
  let := SimpleClass.fintype ℂ (Center A)
  let F := (Local.generated i.rep).property.ι
  have hp : (p.restrict F).IsSpherical := hs.restrict F
  let a : F.obj x.rep ≅ i.rep := iso.some
  let e : x.rep ≅ x.repᘁ := F.preimageIso (a ≪≫ self.some ≪≫ dualIso a ≪≫
    PivotalTransport.dualComparison F x.rep)
  have two := (IsTensorGenerator.card_of_selfDual ℂ gen e.symm).resolve_left
    (nontrivial_degree (Local.generated i.rep) x i a nz)
  apply of_center_case _ hp x gen
  intro degree br _ nil n hn _ _ _ _ _ _
  have even := even_spectrum _ hp x gen two
  by_contra fail
  obtain ⟨V,l,out,joint⟩ := joint_of_failure _ hp (simpleDoubleDualIso ℂ) x fail
  have obs := joint.signed x out n
  have twists := (joint.center.twists x out).2 ⟨e⟩
  have missing : ¬ IsIntegral ℤ ((∑ j : SimpleClass A, pivotalDimension ℂ (p.restrict F) j.rep ^ 2) /
      pivotalDimension ℂ (p.restrict F) x.rep) := by
    intro h
    apply fail
    rw [intrinsic_eq_spherical _ _ hp,squaredNorm_eq_pivotal_sq _ hp,← div_pow]
    exact h.pow 2
  have large (m : ℕ) : 4 ≤ (Finset.univ.filter (· ∈ piece A m (fusionUnitClass ℂ))).card := by
    by_contra! small
    exact fail (divisibility_of_stage_le_three (C := A) (n := m) (by omega)
      (simpleDoubleDualIso ℂ) x.rep (simpleDoubleDualIso ℂ x))
  obtain ⟨y,hy,hv⟩ := obs.meets x
  have ne : y ≠ x := fun h => obs.outside (h ▸ hv)
  have excess := terminal_excess hn x gen two (large n) hy ne
  have six : 6 ≤ Fintype.card (SimpleClass A) := by
    have le := grading_le_orbits hn
    rw [two] at le
    exact (Nat.add_le_add_right le 4).trans (excess n)
  have norm : squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x) =
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) := by
    let : Simple (F.obj x.rep) := Simple.of_iso a
    let u := BalancedCover.comparison.app (F.obj x.rep)
    rw [← squaredNormOfIso_map ℂ F (simpleDoubleDualIso ℂ x) u]
    exact squaredNormOfIso_congr ℂ a u _
  refine fail (test (Local.generated i.rep) _ hp x iso norm gen ⟨e⟩ two six large excess
    V l out joint (fun _ hz => spectrum_neg _ hp x gen two hz)
    even ?_ degree br nil)
  by_cases h : (spectrum _ hp x).card = 4
  · exact Or.inl ⟨h,integral_four_of_no_cubic _ hp x e gen (no_cubic_of_order_two x e gen two) h missing⟩
  right
  obtain ⟨k,hk⟩ := even
  omega

theorem of_marked_norm [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical) (i : SimpleClass C)
    (self : Nonempty (i.rep ≅ i.repᘁ))
    (nz : (semisimpleUniversalGrading ℂ C).degree i ≠ 1)
    (test : DegreeTwoNormTest (squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)) := by
  apply of_marked_subcategory p hs i self nz
  intro S _ _ _ q hq y _ h
  exact test S.Category q hq y h

theorem four_mul_pivotal_norm [Fintype (SimpleClass C)] (p : PivotalStructure C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (e : i.rep ≅ i.repᘁ)
    (test : DegreeTwoNormTest (squaredNormOfIso ℂ (s i))) :
    IsIntegral ℤ (4 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  obtain ⟨b,hb⟩ := marked_lift p i
  rw [← signed_quotient_eq s i b]
  apply of_marked_norm (coverPivotal C) (coverPivotal_spherical C) _
    (signed_selfDual b i e) hb
  rw [squaredNorm_eq_pivotal_sq _ (coverPivotal_spherical C),signed_square b i (s i)]
  exact test

theorem sixteen_mul_selfDual_norm (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) (e : X ≅ Xᘁ)
    (test : DegreeTwoNormTest (squaredNormOfIso ℂ u)) :
    IsIntegral ℤ (16 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u)) := by
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let i := SimpleClass.of X
  let a := SimpleClass.repOfIso X
  let b : i.rep ≅ i.repᘁ := a ≪≫ e ≪≫ dualIso a
  have h := four_mul_pivotal_norm (coverPivotal C) (simpleDoubleDualIso ℂ) _
    (signed_selfDual false i b).some (by
      rw [squaredNorm_eq_pivotal_sq _ (coverPivotal_spherical C),signed_square false i (s i),
        squaredNormOfIso_congr ℂ a (s i) u]
      exact test)
  rw [signed_quotient_eq s i false,← mul_assoc,squaredNormOfIso_congr ℂ a (s i) u] at h
  norm_num at h
  exact h

variable (test : DegreeTwoGeneratorTest)
include test

theorem of_marked [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical) (i : SimpleClass C)
    (self : Nonempty (i.rep ≅ i.repᘁ))
    (nz : (semisimpleUniversalGrading ℂ C).degree i ≠ 1) :
    IsIntegral ℤ (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)) := by
  exact of_marked_norm p hs i self nz (test.at_norm _)

theorem four_mul_pivotal [Fintype (SimpleClass C)] (p : PivotalStructure C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (e : i.rep ≅ i.repᘁ) :
    IsIntegral ℤ (4 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  exact four_mul_pivotal_norm p s i e (test.at_norm _)

theorem sixteen_mul_selfDual (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) (e : X ≅ Xᘁ) :
    IsIntegral ℤ (16 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u)) := by
  exact sixteen_mul_selfDual_norm s X u e (test.at_norm _)

theorem sixteen_mul (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) :
    IsIntegral ℤ (16 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  by_cases h : Nonempty (i.rep ≅ i.repᘁ)
  · exact sixteen_mul_selfDual test s i.rep (s i) h.some
  obtain ⟨A,c,f,t,Y,sy,v,⟨e⟩,eq⟩ := realize_square C s i h
  have a := sixteen_mul_selfDual test t Y v e
  rw [eq] at a
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [mul_pow,sq (16 : ℂ),mul_assoc]
  exact (show IsIntegral ℤ (16 : ℂ) by exact_mod_cast (isIntegral_natCast (B := ℂ) 16)).mul a

end DeligneExchange

theorem divisibility_of_degree_two_generator_test (test : DegreeTwoGeneratorTest)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C := by
  apply divisibility_of_standard _ C
  intro E _ _ s X _ u
  let i := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s i) u]
  apply isIntegral_of_integral_natCast_mul_pow _ 16 (by decide)
  intro n hn
  obtain ⟨A,c,f,t,j,dim,norm⟩ := exists_deligne_power ℂ s i n hn
  have hc := DeligneExchange.sixteen_mul test t j
  rw [dim,norm,← pow_mul,mul_comm n,pow_mul,← div_pow] at hc
  simpa using hc

theorem degree_two_generator_test_iff : DegreeTwoGeneratorTest ↔
    ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C := by
  refine ⟨fun h C _ _ => divisibility_of_degree_two_generator_test h C,?_⟩
  intro all C _ _ _ _ _ p hs x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact all C (simpleDoubleDualIso ℂ) x.rep (simpleDoubleDualIso ℂ x)

end CatLib.Frobenius
