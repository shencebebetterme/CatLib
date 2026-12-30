/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:52:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiUnits
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.TensorCategory.Equivariantization.Dominance
public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
public import CatLib.TensorCategory.Equivariantization.Rigid
import CatLib.FusionCategory.Grading.TambaraYamagamiImage
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # A large orbit on a prime group of invertibles

Under a tensor functor, coprime orders force every source line to go
to the unit. In an equivariantization each new orbit of nontrivial
lines therefore requires a different nonlinear simple. If the acting
image has exponent two on a prime group, all orbits have size at most
two. A rank inequality rules this out in dimensions 20 and 21.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

private theorem inverse_or_fixed {G : Type*} [Group G] (prime : (Nat.card G).Prime)
    (f : G →* G) (x : G) (sq : f (f x) = x) :
    f x = x ∨ f x = x⁻¹ := by
  by_cases fix : f x = x
  · exact Or.inl fix
  right
  let : Fact (Nat.card G).Prime := ⟨prime⟩
  have ne : f x * x⁻¹ ≠ 1 := by simpa only [ne_eq,mul_inv_eq_one] using fix
  have inv : f (f x * x⁻¹) = (f x * x⁻¹)⁻¹ := by
    rw [map_mul,map_inv,sq,mul_inv_rev,inv_inv]
  obtain ⟨n,e⟩ := mem_powers_of_prime_card (g':=x) (G:=G) (p:=Nat.card G) rfl ne
  dsimp only at e
  exact (congrArg f e.symm).trans
    ((map_pow f _ _).trans (by rw [inv,inv_pow,e]))

private theorem two_cover {G W : Type*} [Group G] [Fintype G] [Fintype W]
    (q : {a : G // a ≠ 1} → W)
    (pair : ∀ a b, q a = q b → b.val = a.val ∨ b.val = a.val⁻¹) :
    Nat.card G - 1 ≤ Fintype.card W * 2 := by
  let S := {a : G // a ≠ 1}
  have card : Fintype.card S = Nat.card G - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl (fun a : G => a = 1) |>.trans (by simp)
  by_contra! small
  rw [← card] at small
  obtain ⟨w,hw⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card q small
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_trans (by decide : 0 < 2) hw)
  let t : S := ⟨a.val⁻¹,by simpa using a.property⟩
  have sub : Finset.univ.filter (fun b => q b = w) ⊆ ({a,t} : Finset S) := by
    intro b hb
    have eq := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact (pair a b eq).imp Subtype.ext Subtype.ext
  exact hw.not_ge ((Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (by simp)))

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {D : Type*} [Category* D] [FusionCategory ℂ D]

/-- Coprime orders force the kernel of a tensor functor to contain all lines. -/
theorem quotient_vacuum (co : Nat.Coprime (Nat.card (Skeleton C)ˣ) (Nat.card (Skeleton D)ˣ))
    (F : C ⥤ D) [F.Monoidal] (X : C) (hx : IsTensorInvertible X) :
    toSkeleton (F.obj X) = 1 := by
  let a := ((isTensorInvertible_iff_isUnit X).mp hx).unit
  let b := Units.map (Skeleton.monoidHom F) a
  have e : b = 1 := (pow_eq_one_iff_of_coprime co).mp ⟨by
    unfold b
    rw [← map_pow,pow_card_eq_one',map_one],pow_card_eq_one'⟩
  refine Eq.trans ?_ (congrArg Units.val e)
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨F.mapIso (fromSkeletonToSkeletonIso X).symm⟩

variable [Fintype (SimpleClass C)]
    {H : Type*} [Group H] [Fintype H] [CategoricalGroupAction H D] [TensorGroupAction ℂ H D]
local notation "L" => (Skeleton D)ˣ
local notation "P" => ClosedSimpleClasses.invertibles ℂ C
set_option quotPrecheck false
local notation "J" => {i : SimpleClass C // ¬(P).mem i}

omit [Fintype (SimpleClass C)] in
private theorem nonlinear_support (co : Nat.Coprime (Nat.card (Skeleton C)ˣ) (Nat.card (L)))
    (F : C ⥤ D) [F.Monoidal] [F.Additive] (dom : IsDominant F)
    (a : {x : L // x ≠ 1}) : ∃ i : J, ∃ f : PointedBraiding.rep a.val ⟶ F.obj i.val.rep, f ≠ 0 := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  let X := PointedBraiding.rep a.val
  let : Simple X := (PointedBraiding.invertible _).simple
  obtain ⟨i,occ⟩ := TensorConstituents.surjective_of_dominant ℂ F dom (SimpleClass.of X)
  have bad : ¬ IsTensorInvertible i.rep := by
    intro inv
    obtain ⟨e⟩ := TensorConstituents.iso_of_invertible ℂ F occ inv
    have q := (toSkeleton_eq_toSkeleton_iff.mpr ⟨(SimpleClass.repOfIso X).symm ≪≫ e⟩).trans
      (quotient_vacuum co F i.rep inv)
    exact a.property (Units.ext ((toSkeleton_fromSkeleton_obj a.val.val).symm.trans q))
  obtain ⟨f,hf⟩ := occ
  refine ⟨⟨i,bad⟩,(SimpleClass.repOfIso X).inv ≫ f,fun z => hf ?_⟩
  simpa using congrArg ((SimpleClass.repOfIso X).hom ≫ ·) z

theorem exists_moved_square_of_card
    (prime : (Nat.card (L)).Prime)
    (co : Nat.Coprime (Nat.card (Skeleton C)ˣ) (Nat.card (L)))
    (small : (Fintype.card (SimpleClass C) - Nat.card (Skeleton C)ˣ) * 2 < Nat.card (L) - 1)
    (E : C ≌ EquivariantObject H D) [E.functor.Monoidal] :
    ∃ (g : H) (X : D), IsTensorInvertible X ∧
      ¬ Nonempty ((act D g).obj ((act D g).obj X) ≅ X) := by
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  let : Finite (L) := Nat.finite_of_card_ne_zero prime.ne_zero
  let := Fintype.ofFinite (L)
  let F := E.functor ⋙ forget H D
  choose q t nt using nonlinear_support co F (dominant_forget E)
  by_contra! trivial
  have rank : Fintype.card (J) = Fintype.card (SimpleClass C) - Nat.card (Skeleton C)ˣ := by
    rw [Fintype.card_subtype_compl,← Nat.card_congr
      (ClosedSimpleClasses.invertibleLabelsEquiv ℂ (C := C)),Nat.card_eq_fintype_card]
  rw [← rank] at small
  apply small.not_ge
  apply two_cover q
  intro a b eq
  let Y := E.functor.obj (q a).val.rep
  let : Simple Y := simple_obj E.functor _
  let : Simple (PointedBraiding.rep a.val) := (PointedBraiding.invertible _).simple
  let : Simple (PointedBraiding.rep b.val) := (PointedBraiding.invertible _).simple
  obtain ⟨k,hk⟩ : ∃ k : PointedBraiding.rep b.val ⟶ F.obj (q a).val.rep, k ≠ 0 := by
    rw [eq];exact ⟨t b,nt b⟩
  obtain ⟨g,⟨e⟩⟩ := exists_iso_act_of_nonzero ℂ (Y:=Y) (nt a) hk
  let f := Units.map (Skeleton.monoidHom (act D g))
  have fa : f a.val = b.val := Units.ext
    ((toSkeleton_eq_toSkeleton_iff.mpr ⟨e.symm⟩).trans (toSkeleton_fromSkeleton_obj b.val.val))
  obtain ⟨iso⟩ := trivial g _ (PointedBraiding.invertible a.val)
  have fb : f b.val = a.val := Units.ext
    ((toSkeleton_eq_toSkeleton_iff.mpr ⟨(act D g).mapIso e ≪≫ iso⟩).trans
      (toSkeleton_fromSkeleton_obj a.val.val))
  have comp : f (f a.val) = a.val := by rw [fa,fb]
  simpa only [fa] using inverse_or_fixed prime f a.val comp


end CatLib.EquivariantObject
